/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch033
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch033.coefficient_0996_1093
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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

theorem coefficient_0996_1093 :
    rowColumnCheck integerGrams directData pair0996 1093 = true := by
  apply row_decoded_column integerGrams directData pair0996 pair1093
    1093 pair_query1093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0996 pair1093
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0996 pair1093
      16 60 18 58 0
      0 0 0 0
      pair_query0996.permutations pair_query1093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0996 pair1093
        996 1093 146 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0996 pair_query1093
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 58 60
        136 1 4 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 18 60
        26 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1130 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 58 16
        26 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4038 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 18 16
        136 1 39 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0996_1140 :
    rowColumnCheck integerGrams directData pair0996 1140 = true := by
  apply row_decoded_column integerGrams directData pair0996 pair1140
    1140 pair_query1140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0996 pair1140
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0996 pair1140
      16 60 19 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0996.permutations pair_query1140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0996 pair1140
        996 1140 146 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0996 pair_query1140
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 57 60
        128 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 19 60
        18 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 57 16
        18 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 19 16
        128 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0996_1457 :
    rowColumnCheck integerGrams directData pair0996 1457 = true := by
  apply row_decoded_column integerGrams directData pair0996 pair1457
    1457 pair_query1457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0996 pair1457
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0996 pair1457
      16 60 26 66 0
      0 0 0 0
      pair_query0996.permutations pair_query1457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0996 pair1457
        996 1457 146 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0996 pair_query1457
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 66 60
        160 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 26 60
        50 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 66 16
        50 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 26 16
        160 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0996_1715 :
    rowColumnCheck integerGrams directData pair0996 1715 = true := by
  apply row_decoded_column integerGrams directData pair0996 pair1715
    1715 pair_query1715.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0996 pair1715
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0996 pair1715
      16 60 33 65 0
      0 0 0 0
      pair_query0996.permutations pair_query1715.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0996 pair1715
        996 1715 146 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0996 pair_query1715
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 65 60
        162 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 33 60
        48 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 65 16
        48 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 33 16
        162 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0996_1914 :
    rowColumnCheck integerGrams directData pair0996 1914 = true := by
  apply row_decoded_column integerGrams directData pair0996 pair1914
    1914 pair_query1914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0996 pair1914
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0996 pair1914
      16 60 40 54 0
      0 0 0 0
      pair_query0996.permutations pair_query1914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0996 pair1914
        996 1914 146 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0996 pair_query1914
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 40 54 60
        131 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1112 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 40 60
        17 1 7 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 54 16
        17 1 33 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 40 16
        131 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query2696
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0996_2008 :
    rowColumnCheck integerGrams directData pair0996 2008 = true := by
  apply row_decoded_column integerGrams directData pair0996 pair2008
    2008 pair_query2008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0996 pair2008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0996 pair2008
      16 60 44 50 0
      0 0 0 0
      pair_query0996.permutations pair_query2008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0996 pair2008
        996 2008 146 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0996 pair_query2008
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 50 60
        1 1 7 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 50 44 60
        147 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1122 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 50 16
        147 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query3366
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 44 16
        1 1 33 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1337 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0997_0322 :
    rowColumnCheck integerGrams directData pair0997 322 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair0322
    322 pair_query0322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair0322
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair0322
      16 61 4 64 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0997.permutations pair_query0322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair0322
        997 322 22 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query0322
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 64 61
        6 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 4 61
        16 1 7 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 64 16
        16 1 14 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 4 16
        6 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0997_0997 :
    rowColumnCheck integerGrams directData pair0997 997 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair0997
    997 pair_query0997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair0997
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair0997
      16 61 16 61 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0997.permutations pair_query0997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair0997
        997 997 22 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query0997
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 61 61
        0 0 16 61 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 61 16 61
        22 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1133 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 61 16
        22 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query4103
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 16 16
        0 0 61 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4103 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0997_1187 :
    rowColumnCheck integerGrams directData pair0997 1187 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair1187
    1187 pair_query1187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair1187
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair1187
      16 61 20 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0997.permutations pair_query1187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair1187
        997 1187 22 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query1187
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 57 61
        4 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 20 61
        18 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 57 16
        18 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 20 16
        4 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0997_1239 :
    rowColumnCheck integerGrams directData pair0997 1239 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair1239
    1239 pair_query1239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair1239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair1239
      16 61 21 63 0
      0 0 0 0
      pair_query0997.permutations pair_query1239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair1239
        997 1239 22 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query1239
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 63 61
        68 1 4 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 63 21 61
        82 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1135 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 63 16
        82 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4108 ordered_query4237
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 21 16
        68 1 29 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0997_1283 :
    rowColumnCheck integerGrams directData pair0997 1283 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair1283
    1283 pair_query1283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair1283
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair1283
      16 61 22 62 0
      0 0 0 0
      pair_query0997.permutations pair_query1283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair1283
        997 1283 22 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query1283
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 62 61
        64 1 4 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 22 61
        86 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1134 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 62 16
        86 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4109 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 22 16
        64 1 39 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0997_1497 :
    rowColumnCheck integerGrams directData pair0997 1497 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair1497
    1497 pair_query1497.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair1497
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair1497
      16 61 27 66 0
      0 0 0 0
      pair_query0997.permutations pair_query1497.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair1497
        997 1497 22 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query1497
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 66 61
        36 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 27 61
        50 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 66 16
        50 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 27 16
        36 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0997_1748 :
    rowColumnCheck integerGrams directData pair0997 1748 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair1748
    1748 pair_query1748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair1748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair1748
      16 61 34 65 0
      0 0 0 0
      pair_query0997.permutations pair_query1748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair1748
        997 1748 22 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query1748
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 65 61
        38 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 34 61
        48 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 65 16
        48 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 34 16
        38 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0997_1940 :
    rowColumnCheck integerGrams directData pair0997 1940 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair1940
    1940 pair_query1940.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair1940
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair1940
      16 61 41 54 0
      0 0 0 0
      pair_query0997.permutations pair_query1940.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair1940
        997 1940 22 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query1940
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 54 61
        7 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1113 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 41 61
        17 1 7 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 54 16
        17 1 34 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 41 16
        7 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0997_2009 :
    rowColumnCheck integerGrams directData pair0997 2009 = true := by
  apply row_decoded_column integerGrams directData pair0997 pair2009
    2009 pair_query2009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0997 pair2009
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0997 pair2009
      16 61 44 51 0
      0 0 0 0
      pair_query0997.permutations pair_query2009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0997 pair2009
        997 2009 22 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0997 pair_query2009
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 51 61
        1 1 7 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 51 44 61
        23 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1123 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 51 16
        23 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query3433
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 44 16
        1 1 34 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1377 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0998_0564 :
    rowColumnCheck integerGrams directData pair0998 564 = true := by
  apply row_decoded_column integerGrams directData pair0998 pair0564
    564 pair_query0564.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0998 pair0564
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0998 pair0564
      16 62 8 64 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0998.permutations pair_query0564.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0998 pair0564
        998 564 86 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0998 pair_query0564
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 64 62
        70 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 8 62
        16 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 64 16
        16 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 8 16
        70 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0998_0998 :
    rowColumnCheck integerGrams directData pair0998 998 = true := by
  apply row_decoded_column integerGrams directData pair0998 pair0998
    998 pair_query0998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0998 pair0998
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0998 pair0998
      16 62 16 62 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0998.permutations pair_query0998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0998 pair0998
        998 998 86 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0998 pair_query0998
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 62 62
        0 0 16 62 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 16 62
        86 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1134 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 62 16
        86 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 16 16
        0 0 62 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4170 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0998_1193 :
    rowColumnCheck integerGrams directData pair0998 1193 = true := by
  apply row_decoded_column integerGrams directData pair0998 pair1193
    1193 pair_query1193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0998 pair1193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0998 pair1193
      16 62 20 63 0
      0 0 0 0
      pair_query0998.permutations pair_query1193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0998 pair1193
        998 1193 86 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0998 pair_query1193
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 63 62
        4 1 4 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 63 20 62
        82 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1135 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 63 16
        82 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query4237
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 20 16
        4 1 29 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0998_1233 :
    rowColumnCheck integerGrams directData pair0998 1233 = true := by
  apply row_decoded_column integerGrams directData pair0998 pair1233
    1233 pair_query1233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0998 pair1233
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0998 pair1233
      16 62 21 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0998.permutations pair_query1233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0998 pair1233
        998 1233 86 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0998 pair_query1233
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 57 62
        68 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 21 62
        18 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 57 16
        18 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 21 16
        68 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
