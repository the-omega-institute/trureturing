/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch006.coefficient_1008_1337
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1008_1337 :
    rowColumnCheck integerGrams directData pair1008 1337 = true := by
  apply row_decoded_column integerGrams directData pair1008 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1008 pair1337
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1008 pair1337
      17 22 24 29 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1008.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1008 pair1337
        1008 1337 72 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1008 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 29 22
        32 1 31 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1163 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 24 22
        104 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1168 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 29 17
        104 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1498 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 24 17
        32 1 36 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1461 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1008_1617 :
    rowColumnCheck integerGrams directData pair1008 1617 = true := by
  apply row_decoded_column integerGrams directData pair1008 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1008 pair1617
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1008 pair1617
      17 22 31 36 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1008.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1008 pair1617
        1008 1617 72 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1008 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 36 22
        34 1 21 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1170 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 31 22
        106 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1175 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 36 17
        106 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1505 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 31 17
        34 1 26 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1510 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1071 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1008_1848 :
    rowColumnCheck integerGrams directData pair1008 1848 = true := by
  apply row_decoded_column integerGrams directData pair1008 pair1848
    1848 pair_query1848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1008 pair1848
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1008 pair1848
      17 22 38 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1008.permutations pair_query1848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1008 pair1848
        1008 1848 72 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1008 pair_query1848
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 38 43 22
        3 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1177 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 43 38 22
        75 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1182 ordered_query2568
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 38 43 17
        75 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1512 ordered_query2898
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 38 17
        3 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1517 ordered_query2563
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1008_2093 :
    rowColumnCheck integerGrams directData pair1008 2093 = true := by
  apply row_decoded_column integerGrams directData pair1008 pair2093
    2093 pair_query2093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1008 pair2093
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1008 pair2093
      17 22 48 53 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1008.permutations pair_query2093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1008 pair2093
        1008 2093 72 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1008 pair_query2093
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 48 53 22
        19 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1187 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 53 48 22
        91 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1192 ordered_query3238
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 48 53 17
        91 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1522 ordered_query3568
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 48 17
        19 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1527 ordered_query3233
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1008_2238 :
    rowColumnCheck integerGrams directData pair1008 2238 = true := by
  apply row_decoded_column integerGrams directData pair1008 pair2238
    2238 pair_query2238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1008 pair2238
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1008 pair2238
      17 22 58 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1008.permutations pair_query2238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1008 pair2238
        1008 2238 72 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1008 pair_query2238
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 58 63 22
        18 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1197 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 63 58 22
        90 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1202 ordered_query3908
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 58 63 17
        90 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1532 ordered_query4238
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 58 17
        18 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1537 ordered_query3903
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1009_0031 :
    rowColumnCheck integerGrams directData pair1009 31 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0031
    31 pair_query0031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0031
      17 23 0 31 0
      0 0 0 0
      pair_query1009.permutations pair_query0031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0031
        1009 31 40 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0031
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 31 23
        10 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1139 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 0 23
        34 1 21 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 31 17
        34 1 10 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 0 17
        10 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_0096 :
    rowColumnCheck integerGrams directData pair1009 96 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0096
    96 pair_query0096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0096
      17 23 1 30 0
      0 0 0 0
      pair_query1009.permutations pair_query0096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0096
        1009 96 40 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 30 23
        2 1 11 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1140 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 1 23
        42 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 30 17
        42 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 1 17
        2 1 20 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_0164 :
    rowColumnCheck integerGrams directData pair1009 164 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0164
    164 pair_query0164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0164
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0164
      17 23 2 33 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1009.permutations pair_query0164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0164
        1009 164 40 2 10 8 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0164
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 33 23
        130 2 19 25 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1141 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 2 23
        170 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1172 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 33 17
        170 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1543 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 2 17
        130 2 20 8 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1574 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1009_0227 :
    rowColumnCheck integerGrams directData pair1009 227 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0227
    227 pair_query0227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0227
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0227
      17 23 3 32 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1009.permutations pair_query0227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0227
        1009 227 40 2 10 9 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0227
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 32 23
        138 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1142 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 3 23
        162 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 32 17
        162 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 3 17
        138 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1009_0354 :
    rowColumnCheck integerGrams directData pair1009 354 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0354
    354 pair_query0354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0354
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0354
      17 23 5 34 0
      0 0 0 0
      pair_query1009.permutations pair_query0354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0354
        1009 354 40 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0354
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 34 23
        6 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 34 5 23
        46 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1173 ordered_query0358
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 5 34 17
        46 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1546 ordered_query2295
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 5 17
        6 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_0593 :
    rowColumnCheck integerGrams directData pair1009 593 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0593
    593 pair_query0593.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0593
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0593
      17 23 9 35 0
      0 0 0 0
      pair_query1009.permutations pair_query0593.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0593
        1009 593 40 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0593
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 9 35 23
        70 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1148 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 35 9 23
        110 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1174 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 35 17
        110 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1550 ordered_query2362
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 9 17
        70 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query0620
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_0816 :
    rowColumnCheck integerGrams directData pair1009 816 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0816
    816 pair_query0816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0816
      17 23 13 36 0
      0 0 0 0
      pair_query1009.permutations pair_query0816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0816
        1009 816 40 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0816
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 36 23
        66 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1152 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 13 23
        106 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1175 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 36 17
        106 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 13 17
        66 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_0960 :
    rowColumnCheck integerGrams directData pair1009 960 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair0960
    960 pair_query0960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair0960
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair0960
      17 23 16 24 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1009.permutations pair_query0960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair0960
        1009 960 40 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query0960
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 24 23
        8 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 16 23
        32 1 31 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1163 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 24 17
        32 1 20 21 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 16 17
        8 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1009_1009 :
    rowColumnCheck integerGrams directData pair1009 1009 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair1009
    1009 pair_query1009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1009
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair1009
      17 23 17 23 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1009.permutations pair_query1009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair1009
        1009 1009 40 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1009
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 23 23
        0 0 17 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1156 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 17 23
        40 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 23 17
        40 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 17 17
        0 0 23 17 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1558 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1009_1061 :
    rowColumnCheck integerGrams directData pair1009 1061 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair1061
    1061 pair_query1061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair1061
      17 23 18 26 0
      0 0 0 0
      pair_query1009.permutations pair_query1061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair1061
        1009 1061 40 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1061
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 26 23
        128 1 34 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 18 23
        168 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 26 17
        168 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 18 17
        128 1 5 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_1108 :
    rowColumnCheck integerGrams directData pair1009 1108 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair1108
    1108 pair_query1108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair1108
      17 23 19 25 0
      0 0 0 0
      pair_query1009.permutations pair_query1108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair1108
        1009 1108 40 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1108
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 25 23
        136 1 24 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 19 23
        160 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1164 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 25 17
        160 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 19 17
        136 1 5 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_1851 :
    rowColumnCheck integerGrams directData pair1009 1851 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair1851
    1851 pair_query1851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair1851
      17 23 38 46 0
      0 0 0 0
      pair_query1009.permutations pair_query1851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair1851
        1009 1851 40 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1851
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 38 46 23
        3 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1177 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 46 38 23
        43 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1185 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 46 17
        43 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3099
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 38 17
        3 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query2563
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_2096 :
    rowColumnCheck integerGrams directData pair1009 2096 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair2096
    2096 pair_query2096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair2096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair2096
      17 23 48 56 0
      0 0 0 0
      pair_query1009.permutations pair_query2096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair2096
        1009 2096 40 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query2096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 48 56 23
        19 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1187 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 56 48 23
        59 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1195 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 56 17
        59 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3769
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 48 17
        19 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3233
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1009_2241 :
    rowColumnCheck integerGrams directData pair1009 2241 = true := by
  apply row_decoded_column integerGrams directData pair1009 pair2241
    2241 pair_query2241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair2241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1009 pair2241
      17 23 58 66 0
      0 0 0 0
      pair_query1009.permutations pair_query2241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1009 pair2241
        1009 2241 40 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1009 pair_query2241
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 58 66 23
        18 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1197 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 66 58 23
        58 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1205 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 66 17
        58 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query4439
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 58 17
        18 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3903
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
