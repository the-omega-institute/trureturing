/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch006.coefficient_1337_1337
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1337_1337 :
    rowColumnCheck integerGrams directData pair1337 1337 = true := by
  apply row_decoded_column integerGrams directData pair1337 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1337 pair1337
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1337 pair1337
      24 29 24 29 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1337.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1337 pair1337
        1337 1337 72 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1337 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 29 29
        0 0 24 29 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 24 29
        72 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 29 24
        72 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1967 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 24 24
        0 0 29 24 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1967 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1337_1617 :
    rowColumnCheck integerGrams directData pair1337 1617 = true := by
  apply row_decoded_column integerGrams directData pair1337 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1337 pair1617
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1337 pair1617
      24 29 31 36 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1337.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1337 pair1617
        1337 1617 72 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1337 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 36 29
        2 1 21 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1639 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 31 29
        74 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1644 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 36 24
        74 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1974 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 31 24
        2 1 26 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1979 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1071 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1337_1848 :
    rowColumnCheck integerGrams directData pair1337 1848 = true := by
  apply row_decoded_column integerGrams directData pair1337 pair1848
    1848 pair_query1848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1337 pair1848
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1337 pair1848
      24 29 38 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1337.permutations pair_query1848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1337 pair1848
        1337 1848 72 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1337 pair_query1848
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 38 43 29
        35 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1646 ordered_query2910
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 43 38 29
        107 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1651 ordered_query2575
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 38 43 24
        107 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1981 ordered_query2905
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 43 38 24
        35 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1986 ordered_query2570
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1337_2093 :
    rowColumnCheck integerGrams directData pair1337 2093 = true := by
  apply row_decoded_column integerGrams directData pair1337 pair2093
    2093 pair_query2093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1337 pair2093
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1337 pair2093
      24 29 48 53 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1337.permutations pair_query2093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1337 pair2093
        1337 2093 72 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1337 pair_query2093
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 53 29
        51 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1656 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 53 48 29
        123 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1661 ordered_query3245
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 48 53 24
        123 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1991 ordered_query3575
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 48 24
        51 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1996 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1337_2238 :
    rowColumnCheck integerGrams directData pair1337 2238 = true := by
  apply row_decoded_column integerGrams directData pair1337 pair2238
    2238 pair_query2238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1337 pair2238
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1337 pair2238
      24 29 58 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1337.permutations pair_query2238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1337 pair2238
        1337 2238 72 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1337 pair_query2238
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 63 29
        50 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1666 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 63 58 29
        122 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1671 ordered_query3915
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 58 63 24
        122 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2001 ordered_query4245
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 58 24
        50 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2006 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1338_0017 :
    rowColumnCheck integerGrams directData pair1338 17 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0017
    17 pair_query0017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0017
      24 30 0 17 0
      0 0 0 0
      pair_query1338.permutations pair_query0017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0017
        1338 17 10 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0017
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 17 30
        42 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1608 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 0 30
        32 1 21 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 17 24
        32 1 10 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 0 24
        42 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_0082 :
    rowColumnCheck integerGrams directData pair1338 82 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0082
    82 pair_query0082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0082
      24 30 1 16 0
      0 0 0 0
      pair_query1338.permutations pair_query0082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0082
        1338 82 10 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0082
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 16 30
        34 1 11 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 1 30
        40 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 16 24
        40 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 1 24
        34 1 30 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1201 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_0150 :
    rowColumnCheck integerGrams directData pair1338 150 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0150
    150 pair_query0150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0150
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0150
      24 30 2 19 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1338.permutations pair_query0150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0150
        1338 150 10 2 11 8 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0150
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 19 30
        162 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1610 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 2 30
        168 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1627 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 19 24
        168 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2012 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 2 24
        162 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2029 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1338_0213 :
    rowColumnCheck integerGrams directData pair1338 213 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0213
    213 pair_query0213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0213
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0213
      24 30 3 18 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1338.permutations pair_query0213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0213
        1338 213 10 2 11 9 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0213
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 18 30
        170 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1611 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 3 30
        160 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1626 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 18 24
        160 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2013 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 3 24
        170 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1338_0340 :
    rowColumnCheck integerGrams directData pair1338 340 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0340
    340 pair_query0340.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0340
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0340
      24 30 5 20 0
      0 0 0 0
      pair_query1338.permutations pair_query0340.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0340
        1338 340 10 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0340
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 20 30
        38 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 5 30
        44 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 20 24
        44 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2015 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 5 24
        38 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_0579 :
    rowColumnCheck integerGrams directData pair1338 579 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0579
    579 pair_query0579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0579
      24 30 9 21 0
      0 0 0 0
      pair_query1338.permutations pair_query0579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0579
        1338 579 10 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0579
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 21 30
        102 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 21 9 30
        108 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1629 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 21 24
        108 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2019 ordered_query1431
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 9 24
        102 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_0802 :
    rowColumnCheck integerGrams directData pair1338 802 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair0802
    802 pair_query0802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair0802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair0802
      24 30 13 22 0
      0 0 0 0
      pair_query1338.permutations pair_query0802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair0802
        1338 802 10 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query0802
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 22 30
        98 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 13 30
        104 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1630 ordered_query0901
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 13 22 24
        104 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2023 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 13 24
        98 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_1296 :
    rowColumnCheck integerGrams directData pair1338 1296 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair1296
    1296 pair_query1296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair1296
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair1296
      24 30 23 31 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1338.permutations pair_query1296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair1296
        1338 1296 10 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query1296
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 31 30
        8 1 15 16 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 23 30
        2 1 21 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 31 24
        2 1 30 31 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 23 24
        8 1 6 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0245 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1338_1338 :
    rowColumnCheck integerGrams directData pair1338 1338 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair1338
    1338 pair_query1338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair1338
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair1338
      24 30 24 30 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1338.permutations pair_query1338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair1338
        1338 1338 10 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query1338
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 30 30
        0 0 24 30 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 24 30
        10 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 30 24
        10 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 24 24
        0 0 30 24 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2034 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1338_1383 :
    rowColumnCheck integerGrams directData pair1338 1383 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair1383
    1383 pair_query1383.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair1383
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair1383
      24 30 25 33 0
      0 0 0 0
      pair_query1338.permutations pair_query1383.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair1383
        1338 1383 10 2 11 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query1383
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 33 30
        128 1 35 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 25 30
        138 2 22 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 33 24
        138 2 24 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 25 24
        128 1 6 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0265 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_1423 :
    rowColumnCheck integerGrams directData pair1338 1423 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair1423
    1423 pair_query1423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair1423
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair1423
      24 30 26 32 0
      0 0 0 0
      pair_query1338.permutations pair_query1423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair1423
        1338 1423 10 2 11 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query1423
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 32 30
        136 1 25 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 26 30
        130 2 23 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1640 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 32 24
        130 2 24 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 26 24
        136 1 6 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0275 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_1849 :
    rowColumnCheck integerGrams directData pair1338 1849 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair1849
    1849 pair_query1849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair1849
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair1849
      24 30 38 44 0
      0 0 0 0
      pair_query1338.permutations pair_query1849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair1849
        1338 1849 10 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query1849
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 38 44 30
        35 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1646 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 44 38 30
        41 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1652 ordered_query2576
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 38 44 24
        41 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2048 ordered_query2972
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 38 24
        35 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2054 ordered_query2570
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_2094 :
    rowColumnCheck integerGrams directData pair1338 2094 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair2094
    2094 pair_query2094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair2094
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair2094
      24 30 48 54 0
      0 0 0 0
      pair_query1338.permutations pair_query2094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair2094
        1338 2094 10 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query2094
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 54 30
        51 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1656 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 54 48 30
        57 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1662 ordered_query3246
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 48 54 24
        57 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2058 ordered_query3642
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 48 24
        51 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1338_2239 :
    rowColumnCheck integerGrams directData pair1338 2239 = true := by
  apply row_decoded_column integerGrams directData pair1338 pair2239
    2239 pair_query2239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1338 pair2239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1338 pair2239
      24 30 58 64 0
      0 0 0 0
      pair_query1338.permutations pair_query2239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1338 pair2239
        1338 2239 10 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1338 pair_query2239
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 64 30
        50 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1666 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 64 58 30
        56 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1672 ordered_query3916
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 58 64 24
        56 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2068 ordered_query4312
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 58 24
        50 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
