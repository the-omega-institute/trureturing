/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch036
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch036.coefficient_0790_1278
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0790_1278 :
    rowColumnCheck integerGrams directData pair0790 1278 = true := by
  apply row_decoded_column integerGrams directData pair0790 pair1278
    1278 pair_query1278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0790 pair1278
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0790 pair1278
      12 64 22 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0790.permutations pair_query1278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0790 pair1278
        790 1278 82 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0790 pair_query1278
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 57 64
        2 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 57 22 64
        80 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0861 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 57 12
        80 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4310 ordered_query3831
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 22 12
        2 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0790_1574 :
    rowColumnCheck integerGrams directData pair0790 1574 = true := by
  apply row_decoded_column integerGrams directData pair0790 pair1574
    1574 pair_query1574.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0790 pair1574
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0790 pair1574
      12 64 29 66 0
      0 0 0 0
      pair_query0790.permutations pair_query1574.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0790 pair1574
        790 1574 82 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0790 pair_query1574
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 66 64
        34 1 6 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 66 29 64
        112 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0870 ordered_query2007
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 29 66 12
        112 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4317 ordered_query4434
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 29 12
        34 1 29 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0790_1811 :
    rowColumnCheck integerGrams directData pair0790 1811 = true := by
  apply row_decoded_column integerGrams directData pair0790 pair1811
    1811 pair_query1811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0790 pair1811
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0790 pair1811
      12 64 36 65 0
      0 0 0 0
      pair_query0790.permutations pair_query1811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0790 pair1811
        790 1811 82 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0790 pair_query1811
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 65 64
        32 1 6 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 65 36 64
        114 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0869 ordered_query2476
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 36 65 12
        114 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4324 ordered_query4367
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 36 12
        32 1 39 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0790_1989 :
    rowColumnCheck integerGrams directData pair0790 1989 = true := by
  apply row_decoded_column integerGrams directData pair0790 pair1989
    1989 pair_query1989.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0790 pair1989
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0790 pair1989
      12 64 43 54 0
      0 0 0 0
      pair_query0790.permutations pair_query1989.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0790 pair1989
        790 1989 82 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0790 pair_query1989
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 54 64
        1 1 6 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 54 43 64
        83 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0858 ordered_query2945
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 43 54 12
        83 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4331 ordered_query3630
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 43 12
        1 1 37 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0790_2011 :
    rowColumnCheck integerGrams directData pair0790 2011 = true := by
  apply row_decoded_column integerGrams directData pair0790 pair2011
    2011 pair_query2011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0790 pair2011
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0790 pair2011
      12 64 44 53 0
      0 0 0 0
      pair_query0790.permutations pair_query2011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0790 pair2011
        790 2011 82 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0790 pair_query2011
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 44 53 64
        67 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0848 ordered_query3615
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 44 64
        17 1 6 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 53 12
        17 1 37 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 53 44 12
        67 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4341 ordered_query2960
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0791_0791 :
    rowColumnCheck integerGrams directData pair0791 791 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair0791
    791 pair_query0791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair0791
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair0791
      12 65 12 65 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0791.permutations pair_query0791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair0791
        791 791 114 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query0791
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 65 65
        0 0 12 65 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0869 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 65 12 65
        114 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0869 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 65 12
        114 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query4367
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 12 12
        0 0 65 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4367 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0791_1287 :
    rowColumnCheck integerGrams directData pair0791 1287 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1287
    1287 pair_query1287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1287
      12 65 22 66 0
      0 0 0 0
      pair_query0791.permutations pair_query1287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1287
        791 1287 114 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1287
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 66 65
        2 1 6 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 66 22 65
        112 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0870 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 66 12
        112 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4377 ordered_query4434
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 22 12
        2 1 29 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0791_1328 :
    rowColumnCheck integerGrams directData pair0791 1328 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1328
    1328 pair_query1328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1328
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1328
      12 65 23 63 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0791.permutations pair_query1328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1328
        791 1328 114 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1328
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 23 63 65
        98 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0827 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 23 65
        16 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 63 12
        16 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 23 12
        98 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query1553
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0791_1493 :
    rowColumnCheck integerGrams directData pair0791 1493 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1493
    1493 pair_query1493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1493
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1493
      12 65 27 62 0
      0 0 0 0
      pair_query0791.permutations pair_query1493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1493
        791 1493 114 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1493
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 27 62 65
        102 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0831 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 27 65
        20 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0866 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 62 12
        20 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 27 12
        102 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query1821
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0791_1531 :
    rowColumnCheck integerGrams directData pair0791 1531 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1531
    1531 pair_query1531.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1531
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1531
      12 65 28 61 0
      0 0 0 0
      pair_query0791.permutations pair_query1531.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1531
        791 1531 114 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1531
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 61 65
        38 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0832 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 61 28 65
        84 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0865 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 61 12
        84 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query4099
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 28 12
        38 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4416 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0791_1565 :
    rowColumnCheck integerGrams directData pair0791 1565 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1565
    1565 pair_query1565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1565
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1565
      12 65 29 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0791.permutations pair_query1565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1565
        791 1565 114 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1565
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 57 65
        34 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 57 29 65
        80 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0861 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 57 12
        80 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query3831
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 29 12
        34 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0791_1810 :
    rowColumnCheck integerGrams directData pair0791 1810 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1810
    1810 pair_query1810.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1810
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1810
      12 65 36 64 0
      0 0 0 0
      pair_query0791.permutations pair_query1810.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1810
        791 1810 114 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1810
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 64 65
        32 1 6 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 64 36 65
        82 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0868 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 64 12
        82 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4391 ordered_query4300
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 36 12
        32 1 29 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0791_1990 :
    rowColumnCheck integerGrams directData pair0791 1990 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair1990
    1990 pair_query1990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair1990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair1990
      12 65 43 55 0
      0 0 0 0
      pair_query0791.permutations pair_query1990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair1990
        791 1990 114 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query1990
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 55 65
        1 1 6 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 55 43 65
        115 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0859 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 55 12
        115 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query3697
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 43 12
        1 1 38 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0791_2033 :
    rowColumnCheck integerGrams directData pair0791 2033 = true := by
  apply row_decoded_column integerGrams directData pair0791 pair2033
    2033 pair_query2033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0791 pair2033
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0791 pair2033
      12 65 45 53 0
      0 0 0 0
      pair_query0791.permutations pair_query2033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0791 pair2033
        791 2033 114 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0791 pair_query2033
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 45 53 65
        99 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0849 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 45 65
        17 1 6 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 53 12
        17 1 38 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 45 12
        99 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query3027
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0792_0792 :
    rowColumnCheck integerGrams directData pair0792 792 = true := by
  apply row_decoded_column integerGrams directData pair0792 pair0792
    792 pair_query0792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0792 pair0792
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0792 pair0792
      12 66 12 66 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0792.permutations pair_query0792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0792 pair0792
        792 792 112 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0792 pair_query0792
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 66 66
        0 0 12 66 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0870 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 66 12 66
        112 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0870 ordered_query0870
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 12 66 12
        112 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4434 ordered_query4434
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 12 12
        0 0 66 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4434 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0792_1286 :
    rowColumnCheck integerGrams directData pair0792 1286 = true := by
  apply row_decoded_column integerGrams directData pair0792 pair1286
    1286 pair_query1286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0792 pair1286
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0792 pair1286
      12 66 22 65 0
      0 0 0 0
      pair_query0792.permutations pair_query1286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0792 pair1286
        792 1286 112 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0792 pair_query1286
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 65 66
        2 1 6 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 65 22 66
        114 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0869 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 65 12
        114 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4444 ordered_query4367
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 22 12
        2 1 39 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0792_1572 :
    rowColumnCheck integerGrams directData pair0792 1572 = true := by
  apply row_decoded_column integerGrams directData pair0792 pair1572
    1572 pair_query1572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0792 pair1572
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0792 pair1572
      12 66 29 64 0
      0 0 0 0
      pair_query0792.permutations pair_query1572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0792 pair1572
        792 1572 112 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0792 pair_query1572
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 64 66
        34 1 6 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 64 29 66
        82 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0868 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 64 12
        82 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4451 ordered_query4300
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 29 12
        34 1 39 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0792_1608 :
    rowColumnCheck integerGrams directData pair0792 1608 = true := by
  apply row_decoded_column integerGrams directData pair0792 pair1608
    1608 pair_query1608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0792 pair1608
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0792 pair1608
      12 66 30 63 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0792.permutations pair_query1608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0792 pair1608
        792 1608 112 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0792 pair_query1608
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 63 66
        96 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0834 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 30 66
        16 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 63 12
        16 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 30 12
        96 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4485 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0792_1745 :
    rowColumnCheck integerGrams directData pair0792 1745 = true := by
  apply row_decoded_column integerGrams directData pair0792 pair1745
    1745 pair_query1745.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0792 pair1745
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0792 pair1745
      12 66 34 62 0
      0 0 0 0
      pair_query0792.permutations pair_query1745.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0792 pair1745
        792 1745 112 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0792 pair_query1745
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 34 62 66
        100 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0838 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 34 66
        20 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0866 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 62 12
        20 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 34 12
        100 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query2290
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
