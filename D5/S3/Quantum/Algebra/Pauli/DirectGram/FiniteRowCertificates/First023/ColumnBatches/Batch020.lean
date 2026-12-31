/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch020
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch020.coefficient_1312_1561
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1312_1561 :
    rowColumnCheck integerGrams directData pair1312 1561 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1561
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1561
      23 47 29 53 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1561
        1312 1561 51 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 53 47
        64 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 29 47
        115 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 53 23
        115 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3178 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 29 23
        64 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1599 :
    rowColumnCheck integerGrams directData pair1312 1599 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1599
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1599
      23 47 30 54 0
      0 0 0 0
      pair_query1312.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1599
        1312 1599 51 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 54 47
        2 1 20 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 30 47
        49 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 54 23
        49 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 30 23
        2 1 8 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_1841 :
    rowColumnCheck integerGrams directData pair1312 1841 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1841
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1841
      23 47 37 65 0
      0 0 0 0
      pair_query1312.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1841
        1312 1841 51 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 65 47
        35 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 37 47
        16 1 8 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 65 23
        16 1 20 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 37 23
        35 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_2024 :
    rowColumnCheck integerGrams directData pair1312 2024 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair2024
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair2024
      23 47 44 66 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1312.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair2024
        1312 2024 51 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 66 47
        33 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1585 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 44 47
        18 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1607 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 66 23
        18 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3193 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 44 23
        33 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3215 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1312_2037 :
    rowColumnCheck integerGrams directData pair1312 2037 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair2037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair2037
      23 47 45 57 0
      0 0 0 0
      pair_query1312.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair2037
        1312 2037 51 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 57 47
        1 1 8 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 45 47
        50 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 57 23
        50 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 45 23
        1 1 20 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_2065 :
    rowColumnCheck integerGrams directData pair1312 2065 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair2065
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair2065
      23 47 46 64 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1312.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair2065
        1312 2065 51 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 64 47
        3 2 8 25 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 46 47
        48 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 64 23
        48 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 46 23
        3 2 20 19 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1313_0121 :
    rowColumnCheck integerGrams directData pair1313 121 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair0121
    121 pair_query0121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair0121
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair0121
      23 48 1 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1313.permutations pair_query0121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair0121
        1313 121 59 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query0121
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 55 48
        42 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 1 48
        17 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 55 23
        17 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3217 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 1 23
        42 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3271 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1313_1042 :
    rowColumnCheck integerGrams directData pair1313 1042 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1042
    1042 pair_query1042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1042
      23 48 17 56 0
      0 0 0 0
      pair_query1313.permutations pair_query1042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1042
        1313 1042 59 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1042
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 56 48
        40 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 17 48
        19 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 56 23
        19 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 17 23
        40 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1313 :
    rowColumnCheck integerGrams directData pair1313 1313 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1313
    1313 pair_query1313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1313
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1313
      23 48 23 48 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1313.permutations pair_query1313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1313
        1313 1313 59 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1313
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 48 48
        0 0 23 48 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 23 48
        59 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 48 23
        59 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 23 23
        0 0 48 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3264 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3239 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1313_1355 :
    rowColumnCheck integerGrams directData pair1313 1355 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1355
    1355 pair_query1355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1355
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1355
      23 48 24 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1313.permutations pair_query1355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1355
        1313 1355 59 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1355
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 47 48
        8 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 24 48
        51 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 47 23
        51 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 24 23
        8 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3263 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1313_1400 :
    rowColumnCheck integerGrams directData pair1313 1400 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1400
    1400 pair_query1400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1400
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1400
      23 48 25 50 0
      0 0 0 0
      pair_query1313.permutations pair_query1400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1400
        1313 1400 59 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1400
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 50 48
        136 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 25 48
        179 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 50 23
        179 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 25 23
        136 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1440 :
    rowColumnCheck integerGrams directData pair1313 1440 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1440
    1440 pair_query1440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1440
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1440
      23 48 26 49 0
      0 0 0 0
      pair_query1313.permutations pair_query1440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1440
        1313 1440 59 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1440
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 49 48
        128 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 26 48
        187 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 49 23
        187 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3242 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 26 23
        128 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1635 :
    rowColumnCheck integerGrams directData pair1313 1635 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1635
    1635 pair_query1635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1635
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1635
      23 48 31 54 0
      0 0 0 0
      pair_query1313.permutations pair_query1635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1635
        1313 1635 59 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1635
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 54 48
        10 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 31 48
        49 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 54 23
        49 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3247 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 31 23
        10 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1870 :
    rowColumnCheck integerGrams directData pair1313 1870 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1870
    1870 pair_query1870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1870
      23 48 38 65 0
      0 0 0 0
      pair_query1313.permutations pair_query1870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1870
        1313 1870 59 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1870
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 65 48
        43 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 38 48
        16 1 8 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 65 23
        16 1 21 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 38 23
        43 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_2038 :
    rowColumnCheck integerGrams directData pair1313 2038 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair2038
    2038 pair_query2038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair2038
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair2038
      23 48 45 58 0
      0 0 0 0
      pair_query1313.permutations pair_query2038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair2038
        1313 2038 59 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query2038
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 58 48
        1 1 8 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 45 48
        58 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 58 23
        58 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3261 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 45 23
        1 1 21 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_0186 :
    rowColumnCheck integerGrams directData pair1314 186 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair0186
    186 pair_query0186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair0186
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair0186
      23 49 2 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1314.permutations pair_query0186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair0186
        1314 186 187 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query0186
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 55 49
        170 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 2 49
        17 1 8 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 55 23
        17 1 12 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 2 23
        170 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1314_1091 :
    rowColumnCheck integerGrams directData pair1314 1091 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1091
    1091 pair_query1091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1091
      23 49 18 56 0
      0 0 0 0
      pair_query1314.permutations pair_query1091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1091
        1314 1091 187 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1091
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 56 49
        168 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 18 49
        19 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 56 23
        19 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 18 23
        168 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_1314 :
    rowColumnCheck integerGrams directData pair1314 1314 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1314
    1314 pair_query1314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1314
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1314
      23 49 23 49 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1314.permutations pair_query1314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1314
        1314 1314 187 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1314
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 49 49
        0 0 23 49 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 23 49
        187 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 49 23
        187 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 23 23
        0 0 49 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3306 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1314_1358 :
    rowColumnCheck integerGrams directData pair1314 1358 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1358
    1358 pair_query1358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1358
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1358
      23 49 24 50 0
      0 0 0 0
      pair_query1314.permutations pair_query1358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1358
        1314 1358 187 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1358
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 50 49
        8 1 5 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 24 49
        179 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 50 23
        179 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 24 23
        8 1 28 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
