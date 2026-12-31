/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch026
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch026.coefficient_1322_1492
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1322_1492 :
    rowColumnCheck integerGrams directData pair1322 1492 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1492
    1492 pair_query1492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1492
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1492
      23 57 27 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1492
        1322 1492 50 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1492
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 61 57
        4 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 27 57
        54 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1602 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 61 23
        54 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3846 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 27 23
        4 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1532 :
    rowColumnCheck integerGrams directData pair1322 1532 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1532
    1532 pair_query1532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1532
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1532
      23 57 28 62 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1532
        1322 1532 50 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1532
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 62 57
        68 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 28 57
        118 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 62 23
        118 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3847 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 28 23
        68 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1571 :
    rowColumnCheck integerGrams directData pair1322 1571 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1571
    1571 pair_query1571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1571
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1571
      23 57 29 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1571
        1322 1571 50 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1571
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 63 57
        64 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 29 57
        114 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1604 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 63 23
        114 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3848 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 29 23
        64 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1609 :
    rowColumnCheck integerGrams directData pair1322 1609 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1609
    1609 pair_query1609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1609
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1609
      23 57 30 64 0
      0 0 0 0
      pair_query1322.permutations pair_query1609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1609
        1322 1609 50 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1609
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 64 57
        2 1 20 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 30 57
        48 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 64 23
        48 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 30 23
        2 1 9 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_1831 :
    rowColumnCheck integerGrams directData pair1322 1831 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1831
    1831 pair_query1831.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1831
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1831
      23 57 37 55 0
      0 0 0 0
      pair_query1322.permutations pair_query1831.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1831
        1322 1831 50 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1831
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 55 57
        35 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 37 57
        17 1 8 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 55 23
        17 1 30 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 37 23
        35 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_2014 :
    rowColumnCheck integerGrams directData pair1322 2014 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair2014
    2014 pair_query2014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair2014
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair2014
      23 57 44 56 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1322.permutations pair_query2014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair2014
        1322 2014 50 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query2014
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 56 57
        33 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 44 57
        19 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 56 23
        19 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 44 23
        33 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1322_2027 :
    rowColumnCheck integerGrams directData pair1322 2027 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair2027
    2027 pair_query2027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair2027
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair2027
      23 57 45 47 0
      0 0 0 0
      pair_query1322.permutations pair_query2027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair2027
        1322 2027 50 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query2027
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 47 57
        1 1 8 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 45 57
        51 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 47 23
        51 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 45 23
        1 1 30 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_2055 :
    rowColumnCheck integerGrams directData pair1322 2055 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair2055
    2055 pair_query2055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair2055
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair2055
      23 57 46 54 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1322.permutations pair_query2055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair2055
        1322 2055 50 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query2055
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 54 57
        3 2 8 21 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 46 57
        49 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 54 23
        49 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 46 23
        3 2 24 19 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3873 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1323_0131 :
    rowColumnCheck integerGrams directData pair1323 131 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair0131
    131 pair_query0131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair0131
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair0131
      23 58 1 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1323.permutations pair_query0131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair0131
        1323 131 58 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query0131
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 65 58
        42 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 1 58
        16 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 65 23
        16 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 1 23
        42 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1323_1052 :
    rowColumnCheck integerGrams directData pair1323 1052 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1052
    1052 pair_query1052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1052
      23 58 17 66 0
      0 0 0 0
      pair_query1323.permutations pair_query1052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1052
        1323 1052 58 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1052
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 66 58
        40 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 17 58
        18 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 66 23
        18 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 17 23
        40 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1323 :
    rowColumnCheck integerGrams directData pair1323 1323 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1323
    1323 pair_query1323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1323
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1323
      23 58 23 58 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1323.permutations pair_query1323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1323
        1323 1323 58 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1323
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 58 58
        0 0 23 58 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 23 58
        58 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 58 23
        58 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 23 23
        0 0 58 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3909 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1323_1365 :
    rowColumnCheck integerGrams directData pair1323 1365 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1365
    1365 pair_query1365.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1365
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1365
      23 58 24 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1323.permutations pair_query1365.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1365
        1323 1365 58 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1365
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 57 58
        8 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 24 58
        50 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 57 23
        50 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 24 23
        8 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3943 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1323_1410 :
    rowColumnCheck integerGrams directData pair1323 1410 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1410
    1410 pair_query1410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1410
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1410
      23 58 25 60 0
      0 0 0 0
      pair_query1323.permutations pair_query1410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1410
        1323 1410 58 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1410
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 60 58
        136 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 25 58
        178 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 60 23
        178 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 25 23
        136 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1450 :
    rowColumnCheck integerGrams directData pair1323 1450 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1450
    1450 pair_query1450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1450
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1450
      23 58 26 59 0
      0 0 0 0
      pair_query1323.permutations pair_query1450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1450
        1323 1450 58 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1450
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 59 58
        128 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 26 58
        186 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 59 23
        186 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 26 23
        128 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1645 :
    rowColumnCheck integerGrams directData pair1323 1645 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1645
    1645 pair_query1645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1645
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1645
      23 58 31 64 0
      0 0 0 0
      pair_query1323.permutations pair_query1645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1645
        1323 1645 58 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1645
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 64 58
        10 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 31 58
        48 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 64 23
        48 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 31 23
        10 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1860 :
    rowColumnCheck integerGrams directData pair1323 1860 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1860
    1860 pair_query1860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1860
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1860
      23 58 38 55 0
      0 0 0 0
      pair_query1323.permutations pair_query1860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1860
        1323 1860 58 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1860
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 55 58
        43 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 38 58
        17 1 8 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 55 23
        17 1 31 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 38 23
        43 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_2028 :
    rowColumnCheck integerGrams directData pair1323 2028 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair2028
    2028 pair_query2028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair2028
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair2028
      23 58 45 48 0
      0 0 0 0
      pair_query1323.permutations pair_query2028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair2028
        1323 2028 58 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query2028
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 48 58
        1 1 8 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 45 58
        59 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 48 23
        59 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 45 23
        1 1 31 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1324_0196 :
    rowColumnCheck integerGrams directData pair1324 196 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair0196
    196 pair_query0196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair0196
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair0196
      23 59 2 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1324.permutations pair_query0196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair0196
        1324 196 186 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query0196
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 65 59
        170 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 2 59
        16 1 8 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 65 23
        16 1 12 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 2 23
        170 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1324_1101 :
    rowColumnCheck integerGrams directData pair1324 1101 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1101
    1101 pair_query1101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1101
      23 59 18 66 0
      0 0 0 0
      pair_query1324.permutations pair_query1101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1101
        1324 1101 186 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1101
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 66 59
        168 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 18 59
        18 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 66 23
        18 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 18 23
        168 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
