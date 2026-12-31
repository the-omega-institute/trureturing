/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch004.coefficient_2145_0020
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2145_0020 :
    rowColumnCheck integerGrams directData pair2145 20 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0020
    20 pair_query0020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0020
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0020
      51 54 0 20 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2145.permutations pair_query0020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0020
        2145 20 6 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0020
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 20 54
        21 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 0 54
        19 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3437 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 20 51
        19 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 0 51
        21 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2145_0274 :
    rowColumnCheck integerGrams directData pair2145 274 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0274
    274 pair_query0274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0274
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0274
      51 54 4 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2145.permutations pair_query0274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0274
        2145 274 6 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0274
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 16 54
        17 1 14 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 4 54
        23 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3433 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 16 51
        23 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3622 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 4 51
        17 1 17 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0684 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2145_0337 :
    rowColumnCheck integerGrams directData pair2145 337 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0337
    337 pair_query0337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0337
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0337
      51 54 5 17 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2145.permutations pair_query0337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0337
        2145 337 6 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0337
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 17 54
        25 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3422 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 17 5 54
        31 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3434 ordered_query0389
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 5 17 51
        31 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3623 ordered_query1190
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 5 51
        25 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3635 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2145_0399 :
    rowColumnCheck integerGrams directData pair2145 399 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0399
    399 pair_query0399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0399
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0399
      51 54 6 18 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2145.permutations pair_query0399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0399
        2145 399 6 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0399
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 18 54
        153 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3423 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 18 6 54
        159 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3435 ordered_query0456
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 6 18 51
        159 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3624 ordered_query1257
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 6 51
        153 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2145_0460 :
    rowColumnCheck integerGrams directData pair2145 460 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0460
    460 pair_query0460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0460
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0460
      51 54 7 19 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2145.permutations pair_query0460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0460
        2145 460 6 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0460
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 19 54
        145 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3424 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 19 7 54
        151 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3436 ordered_query0523
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 7 19 51
        151 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3625 ordered_query1324
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 7 51
        145 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3637 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2145_0522 :
    rowColumnCheck integerGrams directData pair2145 522 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0522
      51 54 8 22 0
      0 0 0 0
      pair_query2145.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0522
        2145 522 6 2 6 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 22 54
        81 2 19 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3425 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 22 8 54
        87 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3439 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 22 51
        87 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query1525
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 8 51
        81 2 14 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2145_0747 :
    rowColumnCheck integerGrams directData pair2145 747 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair0747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair0747
      51 54 12 21 0
      0 0 0 0
      pair_query2145.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair0747
        2145 747 6 2 6 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 21 54
        85 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 21 12 54
        83 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3438 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 21 51
        83 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query1458
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 12 51
        85 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2145_1299 :
    rowColumnCheck integerGrams directData pair2145 1299 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair1299
      51 54 23 34 0
      0 0 0 0
      pair_query2145.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair1299
        2145 1299 6 2 6 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 34 54
        55 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 23 54
        49 2 14 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3451 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 34 51
        49 2 19 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 23 51
        55 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2145_1461 :
    rowColumnCheck integerGrams directData pair2145 1461 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair1461
      51 54 27 30 0
      0 0 0 0
      pair_query2145.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair1461
        2145 1461 6 2 6 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 30 54
        51 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 27 54
        53 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 30 51
        53 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 27 51
        51 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2145_1506 :
    rowColumnCheck integerGrams directData pair2145 1506 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1506
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair1506
      51 54 28 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2145.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair1506
        2145 1506 6 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 36 54
        115 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3445 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 36 28 54
        117 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3453 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 36 51
        117 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3646 ordered_query2463
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 28 51
        115 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3654 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2145_1543 :
    rowColumnCheck integerGrams directData pair2145 1543 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1543
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair1543
      51 54 29 35 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2145.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair1543
        2145 1543 6 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 35 54
        119 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 35 29 54
        113 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3452 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 35 51
        113 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3647 ordered_query2396
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 29 51
        119 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2145_1930 :
    rowColumnCheck integerGrams directData pair2145 1930 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair1930
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair1930
      51 54 41 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2145.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair1930
        2145 1930 6 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 44 54
        16 1 24 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3458 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 44 41 54
        22 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3461 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 44 51
        22 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3659 ordered_query2999
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 41 51
        16 1 27 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2145_2145 :
    rowColumnCheck integerGrams directData pair2145 2145 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair2145
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair2145
      51 54 51 54 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2145.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair2145
        2145 2145 6 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 54 54
        0 0 51 54 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 51 54
        6 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 54 51
        6 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 51 51
        0 0 54 51 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3669 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2145_2260 :
    rowColumnCheck integerGrams directData pair2145 2260 = true := by
  apply row_decoded_column integerGrams directData pair2145 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2145 pair2260
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2145 pair2260
      51 54 61 64 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2145.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2145 pair2260
        2145 2260 6 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2145 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 64 54
        1 1 24 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3478 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 61 54
        7 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3481 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 64 51
        7 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3679 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 61 51
        1 1 27 34 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2146_0027 :
    rowColumnCheck integerGrams directData pair2146 27 = true := by
  apply row_decoded_column integerGrams directData pair2146 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0027
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2146 pair0027
      51 55 0 27 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2146.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2146 pair0027
        2146 27 38 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 27 55
        21 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 0 55
        51 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3444 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 27 51
        51 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3685 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 0 51
        21 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3712 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2146_0281 :
    rowColumnCheck integerGrams directData pair2146 281 = true := by
  apply row_decoded_column integerGrams directData pair2146 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0281
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2146 pair0281
      51 55 4 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2146.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2146 pair0281
        2146 281 38 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 23 55
        17 1 14 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 4 55
        55 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3440 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 23 51
        55 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3689 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 4 51
        17 1 18 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0724 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2146_0344 :
    rowColumnCheck integerGrams directData pair2146 344 = true := by
  apply row_decoded_column integerGrams directData pair2146 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0344
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2146 pair0344
      51 55 5 24 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2146.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2146 pair0344
        2146 344 38 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 24 55
        25 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3422 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 24 5 55
        63 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3441 ordered_query0390
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 5 24 51
        63 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3690 ordered_query1659
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 5 51
        25 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3709 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2146_0406 :
    rowColumnCheck integerGrams directData pair2146 406 = true := by
  apply row_decoded_column integerGrams directData pair2146 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0406
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2146 pair0406
      51 55 6 25 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2146.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2146 pair0406
        2146 406 38 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 25 55
        153 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3423 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 25 6 55
        191 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3442 ordered_query0457
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 6 25 51
        191 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3691 ordered_query1726
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 6 51
        153 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3710 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2146_0467 :
    rowColumnCheck integerGrams directData pair2146 467 = true := by
  apply row_decoded_column integerGrams directData pair2146 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0467
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2146 pair0467
      51 55 7 26 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2146.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2146 pair0467
        2146 467 38 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 26 55
        145 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3424 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 26 7 55
        183 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3443 ordered_query0524
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 7 26 51
        183 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3692 ordered_query1793
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 7 51
        145 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3711 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2146_0529 :
    rowColumnCheck integerGrams directData pair2146 529 = true := by
  apply row_decoded_column integerGrams directData pair2146 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2146 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2146 pair0529
      51 55 8 29 0
      0 0 0 0
      pair_query2146.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2146 pair0529
        2146 529 38 2 6 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2146 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 29 55
        81 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3425 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 8 55
        119 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 29 51
        119 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 8 51
        81 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
