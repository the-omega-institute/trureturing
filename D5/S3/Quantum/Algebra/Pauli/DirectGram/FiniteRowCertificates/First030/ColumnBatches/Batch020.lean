/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch020
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch020.coefficient_1601_2022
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1601_2022 :
    rowColumnCheck integerGrams directData pair1601 2022 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair2022
      30 56 44 64 0
      0 0 0 0
      pair_query1601.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair2022
        1601 2022 17 1 9 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 64 56
        35 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2054 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 44 56
        50 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 64 30
        50 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 44 30
        35 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3816 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_2045 :
    rowColumnCheck integerGrams directData pair1601 2045 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair2045
      30 56 45 65 0
      0 0 0 0
      pair_query1601.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair2045
        1601 2045 17 1 9 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 65 56
        3 2 9 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 45 56
        18 2 9 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 65 30
        18 2 23 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3797 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 45 30
        3 2 23 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_2067 :
    rowColumnCheck integerGrams directData pair1601 2067 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair2067
      30 56 46 66 0
      0 0 0 0
      pair_query1601.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair2067
        1601 2067 17 1 9 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 66 56
        1 1 9 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 46 56
        16 1 9 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 66 30
        16 1 29 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 46 30
        1 1 29 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1602_0066 :
    rowColumnCheck integerGrams directData pair1602 66 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair0066
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair0066
      30 57 0 66 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query1602.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair0066
        1602 66 48 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 66 57
        32 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2010 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 0 57
        16 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2076 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 66 30
        16 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 0 30
        32 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3885 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_1602_1001 :
    rowColumnCheck integerGrams directData pair1602 1001 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1001
      30 57 16 65 0
      0 0 0 0
      pair_query1602.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1001
        1602 1001 48 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 65 57
        34 1 30 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 16 57
        18 2 9 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 65 30
        18 2 10 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 16 30
        34 1 9 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1602_1329 :
    rowColumnCheck integerGrams directData pair1602 1329 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1329
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1329
      30 57 23 64 0
      0 0 0 0
      pair_query1602.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1329
        1602 1329 48 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 64 57
        2 1 30 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 23 57
        50 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 64 30
        50 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 23 30
        2 1 9 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1602_1602 :
    rowColumnCheck integerGrams directData pair1602 1602 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1602
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1602
      30 57 30 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query1602.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1602
        1602 1602 48 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 57 57
        0 0 30 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2040 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 30 57
        48 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2067 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 57 30
        48 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 30 30
        0 0 57 30 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3849 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_1602_1639 :
    rowColumnCheck integerGrams directData pair1602 1639 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1639
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1639
      30 57 31 58 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1602.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1639
        1602 1639 48 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 58 57
        8 1 6 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 58 31 57
        56 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2068 ordered_query2134
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 31 58 30
        56 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3850 ordered_query3916
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 31 30
        8 1 9 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0376 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1602_1675 :
    rowColumnCheck integerGrams directData pair1602 1675 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1675
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1675
      30 57 32 59 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1602.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1675
        1602 1675 48 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 59 57
        136 1 6 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 59 32 57
        184 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2069 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 59 30
        184 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3851 ordered_query3983
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 32 30
        136 1 9 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0376 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1602_1710 :
    rowColumnCheck integerGrams directData pair1602 1710 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1710
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1710
      30 57 33 60 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1602.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1710
        1602 1710 48 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 60 57
        128 1 6 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 60 33 57
        176 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2070 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 60 30
        176 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3852 ordered_query4050
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 33 30
        128 1 9 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0376 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1602_1744 :
    rowColumnCheck integerGrams directData pair1602 1744 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1744
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1744
      30 57 34 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1602.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1744
        1602 1744 48 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 61 57
        4 1 6 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 61 34 57
        52 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2071 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 61 30
        52 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3853 ordered_query4117
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 34 30
        4 1 9 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0376 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1602_1777 :
    rowColumnCheck integerGrams directData pair1602 1777 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1777
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1777
      30 57 35 62 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1602.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1777
        1602 1777 48 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 62 57
        68 1 6 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 62 35 57
        116 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2072 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 62 30
        116 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3854 ordered_query4184
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 35 30
        68 1 9 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0376 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1602_1809 :
    rowColumnCheck integerGrams directData pair1602 1809 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1809
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1809
      30 57 36 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1602.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1809
        1602 1809 48 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 63 57
        64 1 6 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 63 36 57
        112 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2073 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 63 30
        112 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3855 ordered_query4251
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 36 30
        64 1 9 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0376 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1602_1832 :
    rowColumnCheck integerGrams directData pair1602 1832 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair1832
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair1832
      30 57 37 56 0
      0 0 0 0
      pair_query1602.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair1832
        1602 1832 48 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 56 57
        33 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 37 57
        17 1 9 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 56 30
        17 1 30 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 37 30
        33 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1602_2013 :
    rowColumnCheck integerGrams directData pair1602 2013 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair2013
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair2013
      30 57 44 55 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1602.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair2013
        1602 2013 48 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 55 57
        35 2 9 21 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2054 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 55 44 57
        19 2 9 21 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2065 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 55 30
        19 2 24 18 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3715
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 44 30
        35 2 24 18 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3874 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1602_2034 :
    rowColumnCheck integerGrams directData pair1602 2034 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair2034
    2034 pair_query2034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair2034
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair2034
      30 57 45 54 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1602.permutations pair_query2034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair2034
        1602 2034 48 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query2034
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 54 57
        3 2 9 21 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 45 57
        51 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 54 30
        51 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 45 30
        3 2 24 18 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1602_2048 :
    rowColumnCheck integerGrams directData pair1602 2048 = true := by
  apply row_decoded_column integerGrams directData pair1602 pair2048
    2048 pair_query2048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1602 pair2048
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1602 pair2048
      30 57 46 47 0
      0 0 0 0
      pair_query1602.permutations pair_query2048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1602 pair2048
        1602 2048 48 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1602 pair_query2048
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 47 57
        1 1 9 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 46 57
        49 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2057 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 47 30
        49 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 46 30
        1 1 30 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1603_0132 :
    rowColumnCheck integerGrams directData pair1603 132 = true := by
  apply row_decoded_column integerGrams directData pair1603 pair0132
    132 pair_query0132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair0132
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1603 pair0132
      30 58 1 66 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1603.permutations pair_query0132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1603 pair0132
        1603 132 56 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1603 pair_query0132
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 66 58
        40 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 1 58
        16 1 9 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 66 30
        16 1 11 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 1 30
        40 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1603_1051 :
    rowColumnCheck integerGrams directData pair1603 1051 = true := by
  apply row_decoded_column integerGrams directData pair1603 pair1051
    1051 pair_query1051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1603 pair1051
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1603 pair1051
      30 58 17 65 0
      0 0 0 0
      pair_query1603.permutations pair_query1051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1603 pair1051
        1603 1051 56 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1603 pair_query1051
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 65 58
        42 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 17 58
        18 2 9 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 65 30
        18 2 11 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 17 30
        42 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
