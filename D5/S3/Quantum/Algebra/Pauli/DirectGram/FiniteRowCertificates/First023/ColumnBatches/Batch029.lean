/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch029
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch029.coefficient_1328_1565
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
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

theorem coefficient_1328_1565 :
    rowColumnCheck integerGrams directData pair1328 1565 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1565
    1565 pair_query1565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1565
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1565
      23 63 29 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1328.permutations pair_query1565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1565
        1328 1565 114 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1565
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 57 63
        64 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 29 63
        50 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 57 23
        50 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 29 23
        64 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4278 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1328_1810 :
    rowColumnCheck integerGrams directData pair1328 1810 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1810
    1810 pair_query1810.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1810
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1810
      23 63 36 64 0
      0 0 0 0
      pair_query1328.permutations pair_query1810.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1810
        1328 1810 114 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1810
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 64 63
        66 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 36 63
        48 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 64 23
        48 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 36 23
        66 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1990 :
    rowColumnCheck integerGrams directData pair1328 1990 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1990
    1990 pair_query1990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1990
      23 63 43 55 0
      0 0 0 0
      pair_query1328.permutations pair_query1990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1990
        1328 1990 114 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1990
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 55 63
        99 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 43 63
        17 1 8 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 55 23
        17 1 36 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 43 23
        99 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4276 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_2033 :
    rowColumnCheck integerGrams directData pair1328 2033 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair2033
    2033 pair_query2033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair2033
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair2033
      23 63 45 53 0
      0 0 0 0
      pair_query1328.permutations pair_query2033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair2033
        1328 2033 114 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query2033
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 53 63
        1 1 8 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 45 63
        115 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 53 23
        115 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 45 23
        1 1 36 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_0066 :
    rowColumnCheck integerGrams directData pair1329 66 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair0066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair0066
      23 64 0 66 0
      0 0 0 0
      pair_query1329.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair0066
        1329 66 48 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 66 64
        34 1 10 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 0 64
        18 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 66 23
        18 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4288 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 0 23
        34 1 29 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1001 :
    rowColumnCheck integerGrams directData pair1329 1001 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1001
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1001
      23 64 16 65 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1329.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1001
        1329 1001 48 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 65 64
        32 1 20 29 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 16 64
        16 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 65 23
        16 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 16 23
        32 1 39 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4353 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1329_1329 :
    rowColumnCheck integerGrams directData pair1329 1329 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1329
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1329
      23 64 23 64 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1329.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1329
        1329 1329 48 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 64 64
        0 0 23 64 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1605 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 23 64
        48 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 64 23
        48 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 23 23
        0 0 64 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4311 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1329_1602 :
    rowColumnCheck integerGrams directData pair1329 1602 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1602
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1602
      23 64 30 57 0
      0 0 0 0
      pair_query1329.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1602
        1329 1602 48 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 57 64
        2 1 20 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 30 64
        50 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 57 23
        50 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 30 23
        2 1 19 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4345 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1639 :
    rowColumnCheck integerGrams directData pair1329 1639 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1639
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1639
      23 64 31 58 0
      0 0 0 0
      pair_query1329.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1639
        1329 1639 48 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 58 64
        10 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 31 64
        58 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query2141
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 31 58 23
        58 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4319 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 31 23
        10 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1675 :
    rowColumnCheck integerGrams directData pair1329 1675 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1675
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1675
      23 64 32 59 0
      0 0 0 0
      pair_query1329.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1675
        1329 1675 48 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 59 64
        138 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 32 64
        186 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 59 23
        186 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4320 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 32 23
        138 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1710 :
    rowColumnCheck integerGrams directData pair1329 1710 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1710
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1710
      23 64 33 60 0
      0 0 0 0
      pair_query1329.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1710
        1329 1710 48 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 60 64
        130 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 33 64
        178 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 60 23
        178 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4321 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 33 23
        130 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4348 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1744 :
    rowColumnCheck integerGrams directData pair1329 1744 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1744
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1744
      23 64 34 61 0
      0 0 0 0
      pair_query1329.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1744
        1329 1744 48 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 61 64
        6 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 34 64
        54 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 61 23
        54 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4322 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 34 23
        6 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4349 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1777 :
    rowColumnCheck integerGrams directData pair1329 1777 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1777
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1777
      23 64 35 62 0
      0 0 0 0
      pair_query1329.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1777
        1329 1777 48 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 62 64
        70 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 35 64
        118 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query2409
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 35 62 23
        118 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4323 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 35 23
        70 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1809 :
    rowColumnCheck integerGrams directData pair1329 1809 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1809
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1809
      23 64 36 63 0
      0 0 0 0
      pair_query1329.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1809
        1329 1809 48 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 63 64
        66 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 36 64
        114 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query2476
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 36 63 23
        114 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4324 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 36 23
        66 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4351 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1832 :
    rowColumnCheck integerGrams directData pair1329 1832 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1832
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1832
      23 64 37 56 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1329.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1832
        1329 1832 48 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 56 64
        35 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 37 64
        19 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1597 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 56 23
        19 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4325 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 37 23
        35 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1329_2013 :
    rowColumnCheck integerGrams directData pair1329 2013 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2013
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair2013
      23 64 44 55 0
      0 0 0 0
      pair_query1329.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair2013
        1329 2013 48 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 55 64
        33 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 44 64
        17 1 8 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 55 23
        17 1 37 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 44 23
        33 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_2034 :
    rowColumnCheck integerGrams directData pair1329 2034 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair2034
    2034 pair_query2034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair2034
      23 64 45 54 0
      0 0 0 0
      pair_query1329.permutations pair_query2034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair2034
        1329 2034 48 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2034
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 54 64
        1 1 8 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 45 64
        49 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 54 23
        49 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4333 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 45 23
        1 1 37 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1498 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_2048 :
    rowColumnCheck integerGrams directData pair1329 2048 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair2048
    2048 pair_query2048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2048
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair2048
      23 64 46 47 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query1329.permutations pair_query2048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair2048
        1329 2048 48 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2048
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 47 64
        3 2 8 20 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 46 64
        51 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 47 23
        51 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 46 23
        3 2 25 19 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_1330_0057 :
    rowColumnCheck integerGrams directData pair1330 57 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0057
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0057
      23 65 0 57 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1330.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0057
        1330 57 16 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 57 65
        34 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 0 65
        50 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1598 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 57 23
        50 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 0 23
        34 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
