/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch017.coefficient_0218_1113
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0218_1113 :
    rowColumnCheck integerGrams directData pair0218 1113 = true := by
  apply row_decoded_column integerGrams directData pair0218 pair1113
    1113 pair_query1113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair1113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0218 pair1113
      3 23 19 30 0
      0 0 0 0
      pair_query0218.permutations pair_query1113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0218 pair1113
        218 1113 162 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0218 pair_query1113
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 30 23
        2 1 3 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 19 23
        160 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 30 3
        160 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 19 3
        2 1 20 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0813 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0218_1905 :
    rowColumnCheck integerGrams directData pair0218 1905 = true := by
  apply row_decoded_column integerGrams directData pair0218 pair1905
    1905 pair_query1905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair1905
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0218 pair1905
      3 23 40 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0218.permutations pair_query1905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0218 pair1905
        218 1905 162 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0218 pair_query1905
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 45 23
        1 1 3 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 40 23
        163 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0246 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 45 3
        163 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1581 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 40 3
        1 1 8 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0333 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0218_2130 :
    rowColumnCheck integerGrams directData pair0218 2130 = true := by
  apply row_decoded_column integerGrams directData pair0218 pair2130
    2130 pair_query2130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair2130
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0218 pair2130
      3 23 50 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0218.permutations pair_query2130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0218 pair2130
        218 2130 162 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0218 pair_query2130
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 55 23
        17 1 3 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 50 23
        179 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0256 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 55 3
        179 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1591 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 50 3
        17 1 8 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0333 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0218_2255 :
    rowColumnCheck integerGrams directData pair0218 2255 = true := by
  apply row_decoded_column integerGrams directData pair0218 pair2255
    2255 pair_query2255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair2255
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0218 pair2255
      3 23 60 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0218.permutations pair_query2255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0218 pair2255
        218 2255 162 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0218 pair_query2255
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 65 23
        16 1 3 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 60 23
        178 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0266 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 65 3
        178 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1601 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 60 3
        16 1 8 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0333 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0219_0025 :
    rowColumnCheck integerGrams directData pair0219 25 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0025
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0025
      3 24 0 25 0
      0 0 0 0
      pair_query0219.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0025
        219 25 170 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 25 24
        128 1 10 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 0 24
        42 2 9 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 25 3
        42 2 17 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1608 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 0 3
        128 1 35 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_0092 :
    rowColumnCheck integerGrams directData pair0219 92 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0092
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0092
      3 24 1 26 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0219.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0092
        219 92 170 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 26 24
        136 1 30 35 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 1 24
        34 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 26 3
        34 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 1 3
        136 1 25 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1020 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0219_0154 :
    rowColumnCheck integerGrams directData pair0219 154 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0154
      3 24 2 23 0
      0 0 0 0
      pair_query0219.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0154
        219 154 170 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 23 24
        8 1 30 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 2 24
        162 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 23 3
        162 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1610 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 2 3
        8 1 15 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_0219 :
    rowColumnCheck integerGrams directData pair0219 219 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0219
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0219
      3 24 3 24 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0219.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0219
        219 219 170 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 24 24
        0 0 3 24 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 3 24
        170 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 24 3
        170 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1611 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 3 3
        0 0 24 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1611 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0219_0408 :
    rowColumnCheck integerGrams directData pair0219 408 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0408
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0408
      3 24 6 27 0
      0 0 0 0
      pair_query0219.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0408
        219 408 170 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 27 24
        12 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 27 6 24
        166 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0228 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 27 3
        166 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1812
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 6 3
        12 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_0643 :
    rowColumnCheck integerGrams directData pair0219 643 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0643
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0643
      3 24 10 28 0
      0 0 0 0
      pair_query0219.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0643
        219 643 170 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 28 24
        76 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 10 24
        230 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0229 ordered_query0694
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 10 28 3
        230 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1618 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 10 3
        76 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_0862 :
    rowColumnCheck integerGrams directData pair0219 862 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0862
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0862
      3 24 14 29 0
      0 0 0 0
      pair_query0219.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0862
        219 862 170 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 29 24
        72 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 29 14 24
        226 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0230 ordered_query0962
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 14 29 3
        226 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1622 ordered_query1946
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 14 3
        72 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_0968 :
    rowColumnCheck integerGrams directData pair0219 968 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0968
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair0968
      3 24 16 32 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0219.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair0968
        219 968 170 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 32 24
        130 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0217 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 16 24
        40 2 9 24 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0233 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 32 3
        40 2 21 18 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1624 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 16 3
        130 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1640 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0219_1019 :
    rowColumnCheck integerGrams directData pair0219 1019 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair1019
      3 24 17 33 0
      0 0 0 0
      pair_query0219.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair1019
        219 1019 170 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 33 24
        138 2 9 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 17 24
        32 1 3 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 33 3
        32 1 21 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0853 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 17 3
        138 2 22 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_1065 :
    rowColumnCheck integerGrams directData pair0219 1065 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1065
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair1065
      3 24 18 30 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0219.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair1065
        219 1065 170 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 30 24
        10 2 9 24 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 18 24
        160 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 30 3
        160 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1626 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 18 3
        10 2 21 18 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0219_1114 :
    rowColumnCheck integerGrams directData pair0219 1114 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair1114
      3 24 19 31 0
      0 0 0 0
      pair_query0219.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair1114
        219 1114 170 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 31 24
        2 1 3 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 19 24
        168 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 31 3
        168 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1627 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 19 3
        2 1 21 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0853 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_1878 :
    rowColumnCheck integerGrams directData pair0219 1878 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1878
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair1878
      3 24 39 45 0
      0 0 0 0
      pair_query0219.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair1878
        219 1878 170 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 45 24
        9 2 9 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 39 24
        163 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query2637
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 39 45 3
        163 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1647 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 39 3
        9 2 6 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1653 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_2113 :
    rowColumnCheck integerGrams directData pair0219 2113 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair2113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair2113
      3 24 49 55 0
      0 0 0 0
      pair_query0219.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair2113
        219 2113 170 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 55 24
        25 2 9 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 49 24
        179 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query3307
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 49 55 3
        179 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1657 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 49 3
        25 2 6 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1663 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0219_2248 :
    rowColumnCheck integerGrams directData pair0219 2248 = true := by
  apply row_decoded_column integerGrams directData pair0219 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair2248
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0219 pair2248
      3 24 59 65 0
      0 0 0 0
      pair_query0219.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0219 pair2248
        219 2248 170 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0219 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 65 24
        24 2 9 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 59 24
        178 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query3977
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 59 65 3
        178 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1667 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 59 3
        24 2 6 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1673 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0220_0024 :
    rowColumnCheck integerGrams directData pair0220 24 = true := by
  apply row_decoded_column integerGrams directData pair0220 pair0024
    24 pair_query0024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0220 pair0024
      3 25 0 24 0
      0 0 0 0
      pair_query0220.permutations pair_query0024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0220 pair0024
        220 24 42 2 9 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0024
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 24 25
        128 1 10 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 0 25
        170 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 24 3
        170 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1675 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 0 3
        128 1 25 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1000 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
