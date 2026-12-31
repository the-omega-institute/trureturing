/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch009.coefficient_0636_0018
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0636_0018 :
    rowColumnCheck integerGrams directData pair0636 18 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0018
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0018
      10 21 0 18 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0636.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0018
        636 18 138 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 18 21
        204 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0670 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 18 0 21
        70 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0688 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 18 10
        70 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1216
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 0 10
        204 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0636_0085 :
    rowColumnCheck integerGrams directData pair0636 85 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0085
      10 21 1 19 0
      0 0 0 0
      pair_query0636.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0085
        636 85 138 2 3 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 19 21
        196 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 19 1 21
        78 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0689 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 19 10
        78 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1283
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 1 10
        196 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0636_0147 :
    rowColumnCheck integerGrams directData pair0636 147 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0147
      10 21 2 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0636.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0147
        636 147 138 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 16 21
        68 1 12 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 2 21
        206 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0686 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 16 10
        206 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 2 10
        68 1 14 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0562 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0636_0212 :
    rowColumnCheck integerGrams directData pair0636 212 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0212
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0212
      10 21 3 17 0
      0 0 0 0
      pair_query0636.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0212
        636 212 138 2 3 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 17 21
        76 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 3 21
        198 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0687 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 17 10
        198 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 3 10
        76 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0636_0401 :
    rowColumnCheck integerGrams directData pair0636 401 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0401
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0401
      10 21 6 20 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0636.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0401
        636 401 138 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 20 21
        64 1 22 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0676 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 20 6 21
        202 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0690 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 20 10
        202 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1413 ordered_query1350
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 6 10
        64 1 24 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0636_0636 :
    rowColumnCheck integerGrams directData pair0636 636 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0636
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0636
      10 21 10 21 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0636.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0636
        636 636 138 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 21 21
        0 0 10 21 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 21 10 21
        138 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0691 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 21 10
        138 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1417
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 10 10
        0 0 21 10 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1417 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0636_0855 :
    rowColumnCheck integerGrams directData pair0636 855 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair0855
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair0855
      10 21 14 22 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0636.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair0855
        636 855 138 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 22 21
        4 1 22 34 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0684 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 22 14 21
        142 3 5 6 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0692 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 22 10
        142 3 12 13 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1484
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 14 10
        4 1 24 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0636_1297 :
    rowColumnCheck integerGrams directData pair0636 1297 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair1297
      10 21 23 32 0
      0 0 0 0
      pair_query0636.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair1297
        636 1297 138 2 3 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 23 32 21
        238 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0693 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 32 23 21
        100 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0702 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 32 10
        100 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query2154
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 23 10
        238 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1551
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0636_1341 :
    rowColumnCheck integerGrams directData pair0636 1341 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1341
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair1341
      10 21 24 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0636.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair1341
        636 1341 138 2 3 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 24 33 21
        230 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0694 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 33 24 21
        108 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0703 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 33 10
        108 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query2221
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 24 10
        230 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1618
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0636_1380 :
    rowColumnCheck integerGrams directData pair0636 1380 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair1380
      10 21 25 30 0
      0 0 0 0
      pair_query0636.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair1380
        636 1380 138 2 3 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 25 30 21
        102 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0695 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 30 25 21
        236 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0700 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 30 10
        236 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query2020
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 25 10
        102 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1685
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0636_1422 :
    rowColumnCheck integerGrams directData pair0636 1422 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1422
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair1422
      10 21 26 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0636.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair1422
        636 1422 138 2 3 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 26 31 21
        110 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0696 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 31 26 21
        228 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0701 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 31 10
        228 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1433 ordered_query2087
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 26 10
        110 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query1752
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0636_1877 :
    rowColumnCheck integerGrams directData pair0636 1877 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair1877
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair1877
      10 21 39 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0636.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair1877
        636 1877 138 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 39 44 21
        69 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0709 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 44 39 21
        207 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0714 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 44 10
        207 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1446 ordered_query2958
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 39 10
        69 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1451 ordered_query2623
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0636_2112 :
    rowColumnCheck integerGrams directData pair0636 2112 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair2112
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair2112
      10 21 49 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0636.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair2112
        636 2112 138 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 49 54 21
        85 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0719 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 54 49 21
        223 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0724 ordered_query3304
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 49 54 10
        223 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1456 ordered_query3628
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 49 10
        85 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3293
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0636_2247 :
    rowColumnCheck integerGrams directData pair0636 2247 = true := by
  apply row_decoded_column integerGrams directData pair0636 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0636 pair2247
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0636 pair2247
      10 21 59 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0636.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0636 pair2247
        636 2247 138 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0636 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 59 64 21
        84 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0729 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 64 59 21
        222 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0734 ordered_query3974
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 59 64 10
        222 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1466 ordered_query4298
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 59 10
        84 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3963
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0637_0151 :
    rowColumnCheck integerGrams directData pair0637 151 = true := by
  apply row_decoded_column integerGrams directData pair0637 pair0151
    151 pair_query0151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0151
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0637 pair0151
      10 22 2 20 0
      0 0 0 0
      pair_query0637.permutations pair_query0151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0637 pair0151
        637 151 142 3 5 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0151
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 20 22
        68 1 12 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 20 2 22
        202 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0690 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 20 10
        202 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query1350
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 2 10
        68 1 34 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1362 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0637_0276 :
    rowColumnCheck integerGrams directData pair0637 276 = true := by
  apply row_decoded_column integerGrams directData pair0637 pair0276
    276 pair_query0276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0637 pair0276
      10 22 4 18 0
      0 0 0 0
      pair_query0637.permutations pair_query0276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0637 pair0276
        637 276 142 3 5 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0276
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 18 22
        200 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 18 4 22
        70 2 3 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0688 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 18 10
        70 2 19 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query1216
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 4 10
        200 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0637_0339 :
    rowColumnCheck integerGrams directData pair0637 339 = true := by
  apply row_decoded_column integerGrams directData pair0637 pair0339
    339 pair_query0339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0339
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0637 pair0339
      10 22 5 19 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0637.permutations pair_query0339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0637 pair0339
        637 339 142 3 5 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0339
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 19 22
        192 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 19 5 22
        78 3 3 5 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0689 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 19 10
        78 3 13 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1479 ordered_query1283
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 5 10
        192 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0637_0397 :
    rowColumnCheck integerGrams directData pair0637 397 = true := by
  apply row_decoded_column integerGrams directData pair0637 pair0397
    397 pair_query0397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0397
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0637 pair0397
      10 22 6 16 0
      0 0 0 0
      pair_query0637.permutations pair_query0397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0637 pair0397
        637 397 142 3 5 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0397
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 16 22
        64 1 22 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 6 22
        206 3 2 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0686 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 16 10
        206 3 13 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 6 10
        64 1 14 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0592 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0637_0458 :
    rowColumnCheck integerGrams directData pair0637 458 = true := by
  apply row_decoded_column integerGrams directData pair0637 pair0458
    458 pair_query0458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0637 pair0458
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0637 pair0458
      10 22 7 17 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0637.permutations pair_query0458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0637 pair0458
        637 458 142 3 5 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0637 pair_query0458
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 17 22
        72 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 7 22
        198 3 3 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0687 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 17 10
        198 3 13 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1481 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 7 10
        72 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
