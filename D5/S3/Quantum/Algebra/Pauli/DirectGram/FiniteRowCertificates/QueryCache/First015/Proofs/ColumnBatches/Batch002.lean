/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch002.coefficient_0900_2272
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0900_2272 :
    rowColumnCheck integerGrams directData pair0900 2272 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair2272
      15 15 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0900.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair2272
        900 2272 0 0 15 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 64 64 15
        210 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1069 ordered_query4303
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0900_2275 :
    rowColumnCheck integerGrams directData pair0900 2275 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair2275
      15 15 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0900.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair2275
        900 2275 0 0 15 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 65 65 15
        242 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1070 ordered_query4370
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0900_2277 :
    rowColumnCheck integerGrams directData pair0900 2277 = true := by
  apply row_decoded_column integerGrams directData pair0900 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0900 pair2277
      15 15 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0900.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0900 pair2277
        900 2277 0 0 15 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0900 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 66 66 15
        240 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1071 ordered_query4437
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0901_0217 :
    rowColumnCheck integerGrams directData pair0901 217 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0217
    217 pair_query0217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0217
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0217
      15 16 3 22 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0901.permutations pair_query0217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0217
        901 217 194 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0217
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 22 16
        64 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1008 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 3 16
        130 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1027 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 22 15
        130 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1075 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 3 15
        64 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0901_0462 :
    rowColumnCheck integerGrams directData pair0901 462 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0462
    462 pair_query0462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0462
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0462
      15 16 7 21 0
      0 0 0 0
      pair_query0901.permutations pair_query0462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0462
        901 462 194 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0462
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 21 16
        68 1 33 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 7 16
        134 3 6 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1026 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 21 15
        134 3 7 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1079 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 7 15
        68 1 4 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0901_0691 :
    rowColumnCheck integerGrams directData pair0901 691 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0691
    691 pair_query0691.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0691
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0691
      15 16 11 20 0
      0 0 0 0
      pair_query0901.permutations pair_query0691.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0691
        901 691 194 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0691
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 20 16
        4 1 33 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 11 16
        198 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1025 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 20 15
        198 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1083 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 11 15
        4 1 4 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0901_0745 :
    rowColumnCheck integerGrams directData pair0901 745 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0745
    745 pair_query0745.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0745
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0745
      15 16 12 19 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0901.permutations pair_query0745.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0745
        901 745 194 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0745
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 19 16
        128 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1017 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 12 16
        66 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 19 15
        66 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 12 15
        128 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0901_0798 :
    rowColumnCheck integerGrams directData pair0901 798 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0798
    798 pair_query0798.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0798
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0798
      15 16 13 18 0
      0 0 0 0
      pair_query0901.permutations pair_query0798.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0798
        901 798 194 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0798
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 18 16
        136 1 33 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 18 13 16
        74 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1023 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 18 15
        74 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query1221
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 13 15
        136 1 4 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0901_0850 :
    rowColumnCheck integerGrams directData pair0901 850 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0850
    850 pair_query0850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0850
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0850
      15 16 14 17 0
      0 0 0 0
      pair_query0901.permutations pair_query0850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0850
        901 850 194 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0850
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 17 16
        8 1 33 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 17 14 16
        202 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1022 ordered_query0954
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 14 17 15
        202 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1086 ordered_query1154
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 14 15
        8 1 4 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0901_0901 :
    rowColumnCheck integerGrams directData pair0901 901 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair0901
    901 pair_query0901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0901
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair0901
      15 16 15 16 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0901.permutations pair_query0901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair0901
        901 901 194 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0901
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 16 16
        0 0 15 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 16 15 16
        194 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1021 ordered_query1021
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 15 16 15
        194 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1087 ordered_query1087
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 15 15
        0 0 16 15 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1087 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0901_1427 :
    rowColumnCheck integerGrams directData pair0901 1427 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair1427
    1427 pair_query1427.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair1427
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair1427
      15 16 26 36 0
      0 0 0 0
      pair_query0901.permutations pair_query1427.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair1427
        901 1427 194 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query1427
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 36 16
        98 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 26 16
        160 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1041 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 36 15
        160 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 26 15
        98 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1108 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0901_1541 :
    rowColumnCheck integerGrams directData pair0901 1541 = true := by
  apply row_decoded_column integerGrams directData pair0901 pair1541
    1541 pair_query1541.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair1541
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0901 pair1541
      15 16 29 33 0
      0 0 0 0
      pair_query0901.permutations pair_query1541.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0901 pair1541
        901 1541 194 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0901 pair_query1541
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 33 16
        162 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 29 16
        96 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1038 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 33 15
        96 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 29 15
        162 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0902_0153 :
    rowColumnCheck integerGrams directData pair0902 153 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0153
    153 pair_query0153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0153
      15 17 2 22 0
      0 0 0 0
      pair_query0902.permutations pair_query0153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0153
        902 153 202 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0153
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 22 17
        72 2 19 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1007 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 2 17
        130 2 4 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1027 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 22 15
        130 2 19 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1141 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 2 15
        72 2 2 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0902_0402 :
    rowColumnCheck integerGrams directData pair0902 402 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0402
    402 pair_query0402.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0402
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0402
      15 17 6 21 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0902.permutations pair_query0402.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0402
        902 402 202 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0402
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 21 17
        76 2 27 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 6 17
        134 3 6 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1026 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 21 15
        134 3 10 12 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 6 15
        76 2 2 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0902_0635 :
    rowColumnCheck integerGrams directData pair0902 635 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0635
    635 pair_query0635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0635
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0635
      15 17 10 20 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0902.permutations pair_query0635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0635
        902 635 202 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0635
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 20 17
        12 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1015 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 10 17
        198 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1025 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 20 15
        198 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1149 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 10 15
        12 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0902_0744 :
    rowColumnCheck integerGrams directData pair0902 744 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0744
    744 pair_query0744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0744
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0744
      15 17 12 18 0
      0 0 0 0
      pair_query0902.permutations pair_query0744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0744
        902 744 202 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0744
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 18 17
        128 1 13 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 18 12 17
        74 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1023 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 18 15
        74 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query1221
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 12 15
        128 1 34 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1363 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0902_0799 :
    rowColumnCheck integerGrams directData pair0902 799 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0799
    799 pair_query0799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0799
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0799
      15 17 13 19 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0902.permutations pair_query0799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0799
        902 799 202 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0799
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 19 17
        136 1 33 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 13 17
        66 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 19 15
        66 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1152 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 13 15
        136 1 24 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0983 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0902_0849 :
    rowColumnCheck integerGrams directData pair0902 849 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0849
    849 pair_query0849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0849
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0849
      15 17 14 16 0
      0 0 0 0
      pair_query0902.permutations pair_query0849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0849
        902 849 202 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0849
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 16 17
        8 1 33 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 16 14 17
        194 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1021 ordered_query0955
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 14 16 15
        194 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1153 ordered_query1087
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 14 15
        8 1 14 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0583 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0902_0902 :
    rowColumnCheck integerGrams directData pair0902 902 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair0902
    902 pair_query0902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0902
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair0902
      15 17 15 17 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0902.permutations pair_query0902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair0902
        902 902 202 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0902
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 17 17
        0 0 15 17 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 17 15 17
        202 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1022 ordered_query1022
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 15 17 15
        202 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1154 ordered_query1154
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 15 15
        0 0 17 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1154 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0902_1386 :
    rowColumnCheck integerGrams directData pair0902 1386 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair1386
    1386 pair_query1386.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair1386
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair1386
      15 17 25 36 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0902.permutations pair_query1386.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair1386
        902 1386 202 3 4 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query1386
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 36 17
        106 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1030 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 25 17
        160 2 4 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1041 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 36 15
        160 2 27 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1164 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 25 15
        106 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1175 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0902_1540 :
    rowColumnCheck integerGrams directData pair0902 1540 = true := by
  apply row_decoded_column integerGrams directData pair0902 pair1540
    1540 pair_query1540.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair1540
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0902 pair1540
      15 17 29 32 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0902.permutations pair_query1540.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0902 pair1540
        902 1540 202 3 4 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0902 pair_query1540
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 32 17
        162 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 32 29 17
        104 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1037 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 32 15
        104 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1168 ordered_query2159
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 29 15
        162 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
