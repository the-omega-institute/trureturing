/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch004.coefficient_1420_1686
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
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

theorem coefficient_1420_1686 :
    rowColumnCheck integerGrams directData pair1420 1686 = true := by
  apply row_decoded_column integerGrams directData pair1420 pair1686
    1686 pair_query1686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1420 pair1686
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1420 pair1686
      26 29 33 36 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1420.permutations pair_query1686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1420 pair1686
        1420 1686 192 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1420 pair_query1686
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 36 29
        2 1 23 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1775 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0956 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 36 33 29
        194 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1778 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 36 26
        194 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1976 ordered_query2438
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 33 26
        2 1 26 33 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1979 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1073 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1420_1903 :
    rowColumnCheck integerGrams directData pair1420 1903 = true := by
  apply row_decoded_column integerGrams directData pair1420 pair1903
    1903 pair_query1903.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1420 pair1903
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1420 pair1903
      26 29 40 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1420.permutations pair_query1903.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1420 pair1903
        1420 1903 192 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1420 pair_query1903
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 40 43 29
        35 2 4 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1782 ordered_query2910
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 43 40 29
        227 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1785 ordered_query2709
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 40 43 26
        227 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1983 ordered_query2907
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 43 40 26
        35 2 7 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1986 ordered_query2706
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0209 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1420_2128 :
    rowColumnCheck integerGrams directData pair1420 2128 = true := by
  apply row_decoded_column integerGrams directData pair1420 pair2128
    2128 pair_query2128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1420 pair2128
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1420 pair2128
      26 29 50 53 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1420.permutations pair_query2128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1420 pair2128
        1420 2128 192 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1420 pair_query2128
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 53 29
        51 2 4 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1792 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 53 50 29
        243 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1795 ordered_query3379
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 50 53 26
        243 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1993 ordered_query3577
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 50 26
        51 2 7 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1996 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0209 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1420_2253 :
    rowColumnCheck integerGrams directData pair1420 2253 = true := by
  apply row_decoded_column integerGrams directData pair1420 pair2253
    2253 pair_query2253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1420 pair2253
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1420 pair2253
      26 29 60 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1420.permutations pair_query2253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1420 pair2253
        1420 2253 192 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1420 pair_query2253
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 63 29
        50 2 4 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1802 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 63 60 29
        242 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1805 ordered_query4049
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 60 63 26
        242 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2003 ordered_query4247
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 60 26
        50 2 7 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2006 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0209 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1421_0019 :
    rowColumnCheck integerGrams directData pair1421 19 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0019
    19 pair_query0019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0019
      26 30 0 19 0
      0 0 0 0
      pair_query1421.permutations pair_query0019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0019
        1421 19 130 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0019
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 0 19 30
        162 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1742 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 0 30
        32 1 23 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0920 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 19 26
        32 1 10 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 0 26
        162 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2029 ordered_query0026
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_0084 :
    rowColumnCheck integerGrams directData pair1421 84 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0084
    84 pair_query0084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0084
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0084
      26 30 1 18 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1421.permutations pair_query0084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0084
        1421 84 130 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0084
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 18 30
        170 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1743 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 1 30
        40 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 18 26
        40 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2011 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 1 26
        170 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2028 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1421_0148 :
    rowColumnCheck integerGrams directData pair1421 148 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0148
    148 pair_query0148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0148
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0148
      26 30 2 17 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1421.permutations pair_query0148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0148
        1421 148 130 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0148
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 17 30
        42 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 2 30
        168 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 17 26
        168 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 2 26
        42 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1421_0211 :
    rowColumnCheck integerGrams directData pair1421 211 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0211
    211 pair_query0211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0211
      26 30 3 16 0
      0 0 0 0
      pair_query1421.permutations pair_query0211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0211
        1421 211 130 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0211
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 16 30
        34 1 13 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 3 30
        160 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1758 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 16 26
        160 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2013 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 3 26
        34 1 30 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_0461 :
    rowColumnCheck integerGrams directData pair1421 461 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0461
    461 pair_query0461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0461
      26 30 7 20 0
      0 0 0 0
      pair_query1421.permutations pair_query0461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0461
        1421 461 130 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0461
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 20 30
        38 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 7 30
        164 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1762 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 20 26
        164 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2017 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 7 26
        38 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_0692 :
    rowColumnCheck integerGrams directData pair1421 692 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0692
    692 pair_query0692.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0692
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0692
      26 30 11 21 0
      0 0 0 0
      pair_query1421.permutations pair_query0692.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0692
        1421 692 130 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0692
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 21 30
        102 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 21 11 30
        228 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1763 ordered_query0767
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 11 21 26
        228 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2021 ordered_query1433
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 11 26
        102 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_0907 :
    rowColumnCheck integerGrams directData pair1421 907 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair0907
    907 pair_query0907.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair0907
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair0907
      26 30 15 22 0
      0 0 0 0
      pair_query1421.permutations pair_query0907.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair0907
        1421 907 130 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query0907
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 22 30
        98 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 22 15 30
        224 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1764 ordered_query1035
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 15 22 26
        224 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2025 ordered_query1500
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 15 26
        98 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_1298 :
    rowColumnCheck integerGrams directData pair1421 1298 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair1298
    1298 pair_query1298.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair1298
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair1298
      26 30 23 33 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1421.permutations pair_query1298.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair1298
        1421 1298 130 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query1298
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 33 30
        128 1 15 16 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 23 30
        2 1 23 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 33 26
        2 1 30 33 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 23 26
        128 1 6 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0245 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1421_1340 :
    rowColumnCheck integerGrams directData pair1421 1340 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair1340
    1340 pair_query1340.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair1340
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair1340
      26 30 24 32 0
      0 0 0 0
      pair_query1421.permutations pair_query1340.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair1340
        1421 1340 130 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query1340
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 32 30
        136 1 35 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 24 30
        10 2 23 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 32 26
        10 2 24 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 24 26
        136 1 6 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0265 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_1381 :
    rowColumnCheck integerGrams directData pair1421 1381 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair1381
    1381 pair_query1381.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair1381
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair1381
      26 30 25 31 0
      0 0 0 0
      pair_query1421.permutations pair_query1381.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair1381
        1421 1381 130 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query1381
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 31 30
        8 1 35 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 25 30
        138 2 23 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1773 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 31 26
        138 2 24 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 25 26
        8 1 6 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0265 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_1421 :
    rowColumnCheck integerGrams directData pair1421 1421 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair1421
    1421 pair_query1421.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair1421
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair1421
      26 30 26 30 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1421.permutations pair_query1421.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair1421
        1421 1421 130 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query1421
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 30 30
        0 0 26 30 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 26 30
        130 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1772 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 30 26
        130 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 26 26
        0 0 30 26 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2036 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1421_1904 :
    rowColumnCheck integerGrams directData pair1421 1904 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair1904
    1904 pair_query1904.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair1904
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair1904
      26 30 40 44 0
      0 0 0 0
      pair_query1421.permutations pair_query1904.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair1904
        1421 1904 130 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query1904
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 40 44 30
        35 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1782 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 44 40 30
        161 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1786 ordered_query2710
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 40 44 26
        161 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2050 ordered_query2974
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 40 26
        35 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2054 ordered_query2706
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_2129 :
    rowColumnCheck integerGrams directData pair1421 2129 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair2129
    2129 pair_query2129.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair2129
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair2129
      26 30 50 54 0
      0 0 0 0
      pair_query1421.permutations pair_query2129.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair2129
        1421 2129 130 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query2129
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 54 30
        51 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 54 50 30
        177 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1796 ordered_query3380
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 50 54 26
        177 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2060 ordered_query3644
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 50 26
        51 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1421_2254 :
    rowColumnCheck integerGrams directData pair1421 2254 = true := by
  apply row_decoded_column integerGrams directData pair1421 pair2254
    2254 pair_query2254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1421 pair2254
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1421 pair2254
      26 30 60 64 0
      0 0 0 0
      pair_query1421.permutations pair_query2254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1421 pair2254
        1421 2254 130 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1421 pair_query2254
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 64 30
        50 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1802 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 64 60 30
        176 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1806 ordered_query4050
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 60 64 26
        176 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2070 ordered_query4314
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 60 26
        50 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1422_0018 :
    rowColumnCheck integerGrams directData pair1422 18 = true := by
  apply row_decoded_column integerGrams directData pair1422 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1422 pair0018
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1422 pair0018
      26 31 0 18 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1422.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1422 pair0018
        1422 18 138 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1422 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 0 18 31
        162 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1742 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 0 31
        40 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1760 ordered_query0031
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 0 18 26
        40 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2077 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 0 26
        162 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2095 ordered_query0026
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
