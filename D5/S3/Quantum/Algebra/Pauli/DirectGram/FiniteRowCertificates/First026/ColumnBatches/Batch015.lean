/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch015.coefficient_1441_1841
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1441_1841 :
    rowColumnCheck integerGrams directData pair1441 1841 = true := by
  apply row_decoded_column integerGrams directData pair1441 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1441 pair1841
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1441 pair1841
      26 50 37 65 0
      0 0 0 0
      pair_query1441.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1441 pair1841
        1441 1841 51 2 4 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1441 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 37 65 50
        163 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1779 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 37 50
        144 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 65 26
        144 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 37 26
        163 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query2505
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1441_2024 :
    rowColumnCheck integerGrams directData pair1441 2024 = true := by
  apply row_decoded_column integerGrams directData pair1441 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1441 pair2024
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1441 pair2024
      26 50 44 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1441.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1441 pair2024
        1441 2024 51 2 4 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1441 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 44 66 50
        161 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1786 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 66 44 50
        146 3 5 17 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1808 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 66 26
        146 3 14 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3394 ordered_query4448
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 44 26
        161 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3416 ordered_query2974
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1441_2037 :
    rowColumnCheck integerGrams directData pair1441 2037 = true := by
  apply row_decoded_column integerGrams directData pair1441 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1441 pair2037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1441 pair2037
      26 50 45 57 0
      0 0 0 0
      pair_query1441.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1441 pair2037
        1441 2037 51 2 4 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1441 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 57 50
        129 2 6 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 57 45 50
        178 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1799 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 57 26
        178 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query3845
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 45 26
        129 2 21 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1441_2065 :
    rowColumnCheck integerGrams directData pair1441 2065 = true := by
  apply row_decoded_column integerGrams directData pair1441 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1441 pair2065
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1441 pair2065
      26 50 46 64 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1441.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1441 pair2065
        1441 2065 51 2 4 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1441 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 46 64 50
        131 3 5 17 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1788 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 64 46 50
        176 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1806 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 64 26
        176 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query4314
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 46 26
        131 3 14 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3414 ordered_query3108
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1442_0496 :
    rowColumnCheck integerGrams directData pair1442 496 = true := by
  apply row_decoded_column integerGrams directData pair1442 pair0496
    496 pair_query0496.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1442 pair0496
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1442 pair0496
      26 51 7 55 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1442.permutations pair_query0496.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1442 pair0496
        1442 496 183 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1442 pair_query0496
        holo_map183 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 55 51
        38 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 7 51
        145 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 55 26
        145 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3424 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 7 26
        38 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1442_1442 :
    rowColumnCheck integerGrams directData pair1442 1442 = true := by
  apply row_decoded_column integerGrams directData pair1442 pair1442
    1442 pair_query1442.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1442 pair1442
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1442 pair1442
      26 51 26 51 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1442.permutations pair_query1442.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1442 pair1442
        1442 1442 183 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1442 pair_query1442
        holo_map183 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 51 51
        0 0 26 51 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1793 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 51 26 51
        183 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1793 ordered_query1793
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 26 51 26
        183 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3443 ordered_query3443
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 26 26
        0 0 51 26 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3443 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1442_1481 :
    rowColumnCheck integerGrams directData pair1442 1481 = true := by
  apply row_decoded_column integerGrams directData pair1442 pair1481
    1481 pair_query1481.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1442 pair1481
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1442 pair1481
      26 51 27 50 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1442.permutations pair_query1481.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1442 pair1481
        1442 1481 183 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1442 pair_query1481
        holo_map183 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 50 51
        132 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 27 51
        51 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 50 26
        51 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 27 26
        132 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3467 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1443_0726 :
    rowColumnCheck integerGrams directData pair1443 726 = true := by
  apply row_decoded_column integerGrams directData pair1443 pair0726
    726 pair_query0726.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1443 pair0726
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1443 pair0726
      26 52 11 55 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1443.permutations pair_query0726.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1443 pair0726
        1443 726 247 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1443 pair_query0726
        holo_map247 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 55 52
        102 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 11 52
        145 2 6 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 55 26
        145 2 12 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3495 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 11 26
        102 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1443_1443 :
    rowColumnCheck integerGrams directData pair1443 1443 = true := by
  apply row_decoded_column integerGrams directData pair1443 pair1443
    1443 pair_query1443.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1443 pair1443
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1443 pair1443
      26 52 26 52 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1443.permutations pair_query1443.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1443 pair1443
        1443 1443 247 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1443 pair_query1443
        holo_map247 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 52 52
        0 0 26 52 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1794 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 52 26 52
        247 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1794 ordered_query1794
        mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 26 52 26
        247 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3510 ordered_query3510
        mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 26 26
        0 0 52 26 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3510 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1443_1520 :
    rowColumnCheck integerGrams directData pair1443 1520 = true := by
  apply row_decoded_column integerGrams directData pair1443 pair1520
    1520 pair_query1520.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1443 pair1520
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1443 pair1520
      26 52 28 50 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1443.permutations pair_query1520.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1443 pair1520
        1443 1520 247 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1443 pair_query1520
        holo_map247 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 50 52
        196 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 28 52
        51 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 50 26
        51 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 28 26
        196 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3534 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1444_0940 :
    rowColumnCheck integerGrams directData pair1444 940 = true := by
  apply row_decoded_column integerGrams directData pair1444 pair0940
    940 pair_query0940.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1444 pair0940
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1444 pair0940
      26 53 15 55 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1444.permutations pair_query0940.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1444 pair0940
        1444 940 243 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1444 pair_query0940
        holo_map243 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 55 53
        98 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 15 53
        145 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 55 26
        145 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 15 26
        98 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3606 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1444_1444 :
    rowColumnCheck integerGrams directData pair1444 1444 = true := by
  apply row_decoded_column integerGrams directData pair1444 pair1444
    1444 pair_query1444.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1444 pair1444
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1444 pair1444
      26 53 26 53 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1444.permutations pair_query1444.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1444 pair1444
        1444 1444 243 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1444 pair_query1444
        holo_map243 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 53 53
        0 0 26 53 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1795 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 53 26 53
        243 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1795 ordered_query1795
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 26 53 26
        243 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3577 ordered_query3577
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 26 26
        0 0 53 26 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3577 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1444_1558 :
    rowColumnCheck integerGrams directData pair1444 1558 = true := by
  apply row_decoded_column integerGrams directData pair1444 pair1558
    1558 pair_query1558.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1444 pair1558
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1444 pair1558
      26 53 29 50 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1444.permutations pair_query1558.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1444 pair1558
        1444 1558 243 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1444 pair_query1558
        holo_map243 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 50 53
        192 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 29 53
        51 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 50 26
        51 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3580 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 29 26
        192 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1445_0251 :
    rowColumnCheck integerGrams directData pair1445 251 = true := by
  apply row_decoded_column integerGrams directData pair1445 pair0251
    251 pair_query0251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1445 pair0251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1445 pair0251
      26 54 3 56 0
      0 0 0 0
      pair_query1445.permutations pair_query0251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1445 pair0251
        1445 251 177 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1445 pair_query0251
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 56 54
        34 1 13 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 56 3 54
        147 3 5 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1798 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 56 26
        147 3 11 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query3778
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 3 26
        34 1 28 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1123 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1445_1138 :
    rowColumnCheck integerGrams directData pair1445 1138 = true := by
  apply row_decoded_column integerGrams directData pair1445 pair1138
    1138 pair_query1138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1445 pair1138
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1445 pair1138
      26 54 19 55 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1445.permutations pair_query1138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1445 pair1138
        1445 1138 177 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1445 pair_query1138
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 55 54
        32 1 23 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 19 54
        145 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 55 26
        145 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 19 26
        32 1 38 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1553 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1445_1445 :
    rowColumnCheck integerGrams directData pair1445 1445 = true := by
  apply row_decoded_column integerGrams directData pair1445 pair1445
    1445 pair_query1445.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1445 pair1445
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1445 pair1445
      26 54 26 54 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1445.permutations pair_query1445.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1445 pair1445
        1445 1445 177 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1445 pair_query1445
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 54 54
        0 0 26 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1796 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 54 26 54
        177 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1796 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 54 26
        177 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3644 ordered_query3644
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 26 26
        0 0 54 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3644 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1445_1595 :
    rowColumnCheck integerGrams directData pair1445 1595 = true := by
  apply row_decoded_column integerGrams directData pair1445 pair1595
    1595 pair_query1595.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1445 pair1595
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1445 pair1595
      26 54 30 50 0
      0 0 0 0
      pair_query1445.permutations pair_query1595.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1445 pair1595
        1445 1595 177 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1445 pair_query1595
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 50 54
        130 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1772 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 30 54
        51 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 50 26
        51 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 30 26
        130 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1445_1630 :
    rowColumnCheck integerGrams directData pair1445 1630 = true := by
  apply row_decoded_column integerGrams directData pair1445 pair1630
    1630 pair_query1630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1445 pair1630
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1445 pair1630
      26 54 31 49 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1445.permutations pair_query1630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1445 pair1630
        1445 1630 177 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1445 pair_query1630
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 49 54
        138 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 49 31 54
        59 3 4 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1791 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 49 26
        59 3 12 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3649 ordered_query3309
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 31 26
        138 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3667 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1445_1664 :
    rowColumnCheck integerGrams directData pair1445 1664 = true := by
  apply row_decoded_column integerGrams directData pair1445 pair1664
    1664 pair_query1664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1445 pair1664
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1445 pair1664
      26 54 32 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1445.permutations pair_query1664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1445 pair1664
        1445 1664 177 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1445 pair_query1664
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 48 54
        10 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 48 32 54
        187 3 4 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1790 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 48 26
        187 3 12 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query3242
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 32 26
        10 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
