/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch005.coefficient_1379_1057
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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

theorem coefficient_1379_1057 :
    rowColumnCheck integerGrams directData pair1379 1057 = true := by
  apply row_decoded_column integerGrams directData pair1379 pair1057
    1057 pair_query1057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1379 pair1057
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1379 pair1057
      25 29 18 22 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1379.permutations pair_query1057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1379 pair1057
        1379 1057 200 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1379 pair_query1057
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 22 29
        32 1 22 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1693 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 18 29
        232 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1697 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 22 25
        232 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1961 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 18 25
        32 1 26 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1379_1379 :
    rowColumnCheck integerGrams directData pair1379 1379 = true := by
  apply row_decoded_column integerGrams directData pair1379 pair1379
    1379 pair_query1379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1379 pair1379
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1379 pair1379
      25 29 25 29 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1379.permutations pair_query1379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1379 pair1379
        1379 1379 200 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1379 pair_query1379
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 29 29
        0 0 25 29 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 25 29
        200 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 29 25
        200 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 25 25
        0 0 29 25 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1968 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1379_1652 :
    rowColumnCheck integerGrams directData pair1379 1652 = true := by
  apply row_decoded_column integerGrams directData pair1379 pair1652
    1652 pair_query1652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1379 pair1652
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1379 pair1652
      25 29 32 36 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1379.permutations pair_query1652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1379 pair1652
        1379 1652 200 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1379 pair_query1652
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 36 29
        2 1 22 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1707 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 36 32 29
        202 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1711 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 36 25
        202 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1975 ordered_query2437
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 32 25
        2 1 26 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1979 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1379_1876 :
    rowColumnCheck integerGrams directData pair1379 1876 = true := by
  apply row_decoded_column integerGrams directData pair1379 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1379 pair1876
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1379 pair1876
      25 29 39 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1379.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1379 pair1876
        1379 1876 200 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1379 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 43 29
        35 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1714 ordered_query2910
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 43 39 29
        235 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1718 ordered_query2642
        mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 39 43 25
        235 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1982 ordered_query2906
        mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 43 39 25
        35 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1986 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1379_2111 :
    rowColumnCheck integerGrams directData pair1379 2111 = true := by
  apply row_decoded_column integerGrams directData pair1379 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1379 pair2111
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1379 pair2111
      25 29 49 53 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1379.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1379 pair2111
        1379 2111 200 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1379 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 49 53 29
        51 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1724 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 53 49 29
        251 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1728 ordered_query3312
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 49 53 25
        251 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1992 ordered_query3576
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 49 25
        51 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1996 ordered_query3308
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1379_2246 :
    rowColumnCheck integerGrams directData pair1379 2246 = true := by
  apply row_decoded_column integerGrams directData pair1379 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1379 pair2246
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1379 pair2246
      25 29 59 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1379.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1379 pair2246
        1379 2246 200 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1379 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 59 63 29
        50 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1734 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 63 59 29
        250 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1738 ordered_query3982
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 59 63 25
        250 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2002 ordered_query4246
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 59 25
        50 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2006 ordered_query3978
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1380_0018 :
    rowColumnCheck integerGrams directData pair1380 18 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0018
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0018
      25 30 0 18 0
      0 0 0 0
      pair_query1380.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0018
        1380 18 138 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 18 30
        170 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1675 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 0 30
        32 1 22 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 18 25
        32 1 10 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 0 25
        170 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_0085 :
    rowColumnCheck integerGrams directData pair1380 85 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0085
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0085
      25 30 1 19 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1380.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0085
        1380 85 138 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 1 19 30
        162 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1676 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 1 30
        40 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 19 25
        40 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 1 25
        162 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2029 ordered_query0092
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1380_0147 :
    rowColumnCheck integerGrams directData pair1380 147 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0147
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0147
      25 30 2 16 0
      0 0 0 0
      pair_query1380.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0147
        1380 147 138 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 16 30
        34 1 12 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1677 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 2 30
        168 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1691 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 16 25
        168 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 2 25
        34 1 30 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_0212 :
    rowColumnCheck integerGrams directData pair1380 212 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0212
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0212
      25 30 3 17 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1380.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0212
        1380 212 138 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 17 30
        42 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1678 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 17 3 30
        160 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1692 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 17 25
        160 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2013 ordered_query1164
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 3 25
        42 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2027 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1380_0401 :
    rowColumnCheck integerGrams directData pair1380 401 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0401
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0401
      25 30 6 20 0
      0 0 0 0
      pair_query1380.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0401
        1380 401 138 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 20 30
        38 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 6 30
        172 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 20 25
        172 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2016 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 6 25
        38 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_0636 :
    rowColumnCheck integerGrams directData pair1380 636 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0636
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0636
      25 30 10 21 0
      0 0 0 0
      pair_query1380.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0636
        1380 636 138 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 21 30
        102 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 10 30
        236 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 21 25
        236 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2020 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 10 25
        102 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_0855 :
    rowColumnCheck integerGrams directData pair1380 855 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair0855
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair0855
      25 30 14 22 0
      0 0 0 0
      pair_query1380.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair0855
        1380 855 138 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 22 30
        98 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1689 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 14 30
        232 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1697 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 22 25
        232 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 14 25
        98 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_1297 :
    rowColumnCheck integerGrams directData pair1380 1297 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair1297
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair1297
      25 30 23 32 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1380.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair1297
        1380 1297 138 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 32 30
        136 1 15 16 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1698 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 23 30
        2 1 22 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1707 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 32 25
        2 1 30 32 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 23 25
        136 1 6 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0245 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1380_1341 :
    rowColumnCheck integerGrams directData pair1380 1341 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair1341
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair1341
      25 30 24 33 0
      0 0 0 0
      pair_query1380.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair1341
        1380 1341 138 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 33 30
        128 1 25 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 24 30
        10 2 22 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1708 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 33 25
        10 2 24 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 24 25
        128 1 6 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0275 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_1380 :
    rowColumnCheck integerGrams directData pair1380 1380 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair1380
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair1380
      25 30 25 30 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1380.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair1380
        1380 1380 138 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 30 30
        0 0 25 30 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 25 30
        138 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1705 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 30 25
        138 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 25 25
        0 0 30 25 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2035 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1380_1422 :
    rowColumnCheck integerGrams directData pair1380 1422 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair1422
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair1422
      25 30 26 31 0
      0 0 0 0
      pair_query1380.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair1422
        1380 1422 138 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 31 30
        8 1 25 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 26 30
        130 2 22 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1706 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 31 25
        130 2 24 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 26 25
        8 1 6 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0275 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_1877 :
    rowColumnCheck integerGrams directData pair1380 1877 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair1877
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair1877
      25 30 39 44 0
      0 0 0 0
      pair_query1380.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair1877
        1380 1877 138 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 44 30
        35 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1714 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 44 39 30
        169 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1719 ordered_query2643
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 39 44 25
        169 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2049 ordered_query2973
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 39 25
        35 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2054 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1380_2112 :
    rowColumnCheck integerGrams directData pair1380 2112 = true := by
  apply row_decoded_column integerGrams directData pair1380 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1380 pair2112
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1380 pair2112
      25 30 49 54 0
      0 0 0 0
      pair_query1380.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1380 pair2112
        1380 2112 138 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1380 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 49 54 30
        51 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1724 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 54 49 30
        185 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1729 ordered_query3313
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 49 54 25
        185 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2059 ordered_query3643
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 49 25
        51 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query3308
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
