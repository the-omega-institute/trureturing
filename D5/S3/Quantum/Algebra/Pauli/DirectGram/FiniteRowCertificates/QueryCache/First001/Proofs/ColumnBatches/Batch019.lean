/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch019
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch019.coefficient_0089_0967
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Ordered001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0089_0967 :
    rowColumnCheck integerGrams directData pair0089 967 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair0967
    967 pair_query0967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair0967
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair0967
      1 23 16 31 0
      0 0 0 0
      pair_query0089.permutations pair_query0967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair0967
        89 967 42 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query0967
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 16 31 23
        10 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0083 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 31 16 23
        32 1 1 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0098 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 31 1
        32 1 20 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2078
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0811 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 16 1
        10 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query1073
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0089_1016 :
    rowColumnCheck integerGrams directData pair0089 1016 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair1016
    1016 pair_query1016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair1016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair1016
      1 23 17 30 0
      0 0 0 0
      pair_query0089.permutations pair_query1016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair1016
        89 1016 42 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query1016
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 30 23
        2 1 1 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0084 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 30 17 23
        40 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0097 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 30 1
        40 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query2011
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 17 1
        2 1 20 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0811 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0089_1068 :
    rowColumnCheck integerGrams directData pair0089 1068 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair1068
    1068 pair_query1068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair1068
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair1068
      1 23 18 33 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0089.permutations pair_query1068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair1068
        89 1068 42 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query1068
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 18 33 23
        130 2 9 25 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0085 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 33 18 23
        168 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0100 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 33 1
        168 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query2212
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 18 1
        130 2 20 18 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query1207
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0089_1115 :
    rowColumnCheck integerGrams directData pair0089 1115 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair1115
    1115 pair_query1115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair1115
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair1115
      1 23 19 32 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0089.permutations pair_query1115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair1115
        89 1115 42 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query1115
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 19 32 23
        138 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0086 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 32 19 23
        160 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0099 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 32 1
        160 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1560 ordered_query2145
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 19 1
        138 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1573 ordered_query1274
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0089_1850 :
    rowColumnCheck integerGrams directData pair0089 1850 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair1850
    1850 pair_query1850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair1850
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair1850
      1 23 38 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0089.permutations pair_query1850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair1850
        89 1850 42 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query1850
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 38 45 23
        1 1 1 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0105 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 45 38 23
        43 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0112 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 45 1
        43 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3016
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 38 1
        1 1 8 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2547
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0331 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0089_2095 :
    rowColumnCheck integerGrams directData pair0089 2095 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair2095
    2095 pair_query2095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair2095
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair2095
      1 23 48 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0089.permutations pair_query2095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair2095
        89 2095 42 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query2095
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 48 55 23
        17 1 1 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0115 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 55 48 23
        59 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0122 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 55 1
        59 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3686
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 48 1
        17 1 8 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3217
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0331 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0089_2240 :
    rowColumnCheck integerGrams directData pair0089 2240 = true := by
  apply row_decoded_column integerGrams directData pair0089 pair2240
    2240 pair_query2240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0089 pair2240
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0089 pair2240
      1 23 58 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0089.permutations pair_query2240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0089 pair2240
        89 2240 42 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0089 pair_query2240
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 58 65 23
        16 1 1 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0125 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 65 58 23
        58 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0132 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 65 1
        58 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1599 ordered_query4356
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 58 1
        16 1 8 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3887
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0331 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0090_0023 :
    rowColumnCheck integerGrams directData pair0090 23 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0023
      1 24 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0090.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0023
        90 23 34 1 1 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 0 23 24
        8 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0067 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 0 24
        42 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0090 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 23 1
        42 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1608 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 0 1
        8 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0001
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0090_0090 :
    rowColumnCheck integerGrams directData pair0090 90 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0090
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0090
      1 24 1 24 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0090.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0090
        90 90 34 1 1 1 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 24 24
        0 0 1 24 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 24 1 24
        34 1 1 1 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0091 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 24 1
        34 1 11 11 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1609
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 1 1
        0 0 24 1 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1609 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0090_0156 :
    rowColumnCheck integerGrams directData pair0090 156 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0156
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0156
      1 24 2 25 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0090.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0156
        90 156 34 1 1 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 2 25 24
        128 1 30 25 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0069 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 25 2 24
        162 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0092 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 25 1
        162 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1610 ordered_query1676
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 2 1
        128 1 35 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0135
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1420 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0090_0221 :
    rowColumnCheck integerGrams directData pair0090 221 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0221
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0221
      1 24 3 26 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0090.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0221
        90 221 34 1 1 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 3 26 24
        136 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0070 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 26 3 24
        170 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0093 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 26 1
        170 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1611 ordered_query1743
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 3 1
        136 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0202
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0090_0285 :
    rowColumnCheck integerGrams directData pair0090 285 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0285
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0285
      1 24 4 27 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0090.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0285
        90 285 34 1 1 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 4 27 24
        12 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0071 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 27 4 24
        46 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0094 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 27 1
        46 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1612 ordered_query1810
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 4 1
        12 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0269
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0090_0528 :
    rowColumnCheck integerGrams directData pair0090 528 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0528
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0528
      1 24 8 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0090.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0528
        90 528 34 1 1 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 8 28 24
        76 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0075 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 28 8 24
        110 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0095 ordered_query0560
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 8 28 1
        110 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1616 ordered_query1877
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 8 1
        76 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0537
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0090_0755 :
    rowColumnCheck integerGrams directData pair0090 755 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0755
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0755
      1 24 12 29 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0090.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0755
        90 755 34 1 1 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 12 29 24
        72 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0079 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 29 12 24
        106 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0096 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 29 1
        106 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1620 ordered_query1944
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 12 1
        72 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0805
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0090_0966 :
    rowColumnCheck integerGrams directData pair0090 966 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair0966
      1 24 16 30 0
      0 0 0 0
      pair_query0090.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair0966
        90 966 34 1 1 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 16 30 24
        10 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0083 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 30 16 24
        40 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0097 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 30 1
        40 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query2011
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 16 1
        10 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query1073
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0090_1017 :
    rowColumnCheck integerGrams directData pair0090 1017 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair1017
      1 24 17 31 0
      0 0 0 0
      pair_query0090.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair1017
        90 1017 34 1 1 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 31 24
        2 1 1 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0084 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 31 17 24
        32 1 1 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0098 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 31 1
        32 1 21 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query2078
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0851 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 17 1
        2 1 21 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0851 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0090_1067 :
    rowColumnCheck integerGrams directData pair0090 1067 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair1067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair1067
      1 24 18 32 0
      0 0 0 0
      pair_query0090.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair1067
        90 1067 34 1 1 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 18 32 24
        130 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0085 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 32 18 24
        160 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0099 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 32 1
        160 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1626 ordered_query2145
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 18 1
        130 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1640 ordered_query1207
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0090_1116 :
    rowColumnCheck integerGrams directData pair0090 1116 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair1116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair1116
      1 24 19 33 0
      0 0 0 0
      pair_query0090.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair1116
        90 1116 34 1 1 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 19 33 24
        138 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0086 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 33 19 24
        168 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0100 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 33 1
        168 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1627 ordered_query2212
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 19 1
        138 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query1274
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0090_1164 :
    rowColumnCheck integerGrams directData pair0090 1164 = true := by
  apply row_decoded_column integerGrams directData pair0090 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0090 pair1164
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0090 pair1164
      1 24 20 34 0
      0 0 0 0
      pair_query0090.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0090 pair1164
        90 1164 34 1 1 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0090 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 20 34 24
        14 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0087 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 34 20 24
        44 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0101 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 34 1
        44 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query2279
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 20 1
        14 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query1341
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
