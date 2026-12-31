/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch015.coefficient_0925_0818
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0925_0818 :
    rowColumnCheck integerGrams directData pair0925 818 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0818
    818 pair_query0818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0818
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0818
      15 40 13 38 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0925.permutations pair_query0818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0818
        925 818 65 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0818
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 38 40
        136 1 33 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1018 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 13 40
        201 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1043 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 38 15
        201 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2693 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 13 15
        136 1 37 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2718 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0925_0872 :
    rowColumnCheck integerGrams directData pair0925 872 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0872
    872 pair_query0872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0872
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0872
      15 40 14 39 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0925.permutations pair_query0872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0872
        925 872 65 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0872
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 39 40
        8 1 33 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1019 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 14 40
        73 3 4 3 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1044 ordered_query0978
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 14 39 15
        73 3 10 9 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2694 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 14 15
        8 1 37 23 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2719 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0925_0925 :
    rowColumnCheck integerGrams directData pair0925 925 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0925
    925 pair_query0925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0925
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0925
      15 40 15 40 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0925.permutations pair_query0925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0925
        925 925 65 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0925
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 40 40
        0 0 15 40 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 15 40
        65 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 40 15
        65 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2695 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 15 15
        0 0 40 15 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2695 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0925_1265 :
    rowColumnCheck integerGrams directData pair0925 1265 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair1265
    1265 pair_query1265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair1265
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair1265
      15 40 22 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0925.permutations pair_query1265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair1265
        925 1265 65 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query1265
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 44 40
        130 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1027 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 44 22 40
        195 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1049 ordered_query1514
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 22 44 15
        195 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2702 ordered_query2963
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 22 15
        130 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2724 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0925_1553 :
    rowColumnCheck integerGrams directData pair0925 1553 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair1553
    1553 pair_query1553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair1553
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair1553
      15 40 29 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0925.permutations pair_query1553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair1553
        925 1553 65 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query1553
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 45 40
        162 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1034 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 45 29 40
        227 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1050 ordered_query1983
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 29 45 15
        227 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2709 ordered_query3030
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 29 15
        162 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2725 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0925_1792 :
    rowColumnCheck integerGrams directData pair0925 1792 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair1792
    1792 pair_query1792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair1792
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair1792
      15 40 36 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0925.permutations pair_query1792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair1792
        925 1792 65 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query1792
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 46 40
        160 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1041 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 46 36 40
        225 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1051 ordered_query2452
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 36 46 15
        225 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2716 ordered_query3097
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 36 15
        160 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2726 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0925_2084 :
    rowColumnCheck integerGrams directData pair0925 2084 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair2084
    2084 pair_query2084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2084
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair2084
      15 40 47 63 0
      0 0 0 0
      pair_query0925.permutations pair_query2084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair2084
        925 2084 65 2 4 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2084
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 47 63 40
        209 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1052 ordered_query4261
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 63 47 40
        144 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1068 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 63 15
        144 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query4236
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 63 47 15
        209 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2743 ordered_query3164
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0925_2153 :
    rowColumnCheck integerGrams directData pair0925 2153 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair2153
    2153 pair_query2153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2153
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair2153
      15 40 51 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0925.permutations pair_query2153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair2153
        925 2153 65 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2153
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 62 40
        213 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1056 ordered_query4194
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 62 51 40
        148 3 6 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1067 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 62 15
        148 3 16 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2731 ordered_query4169
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 62 51 15
        213 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2742 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0925_2167 :
    rowColumnCheck integerGrams directData pair0925 2167 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair2167
    2167 pair_query2167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2167
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair2167
      15 40 52 61 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0925.permutations pair_query2167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair2167
        925 2167 65 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2167
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 52 61 40
        149 3 6 17 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1057 ordered_query4127
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 61 52 40
        212 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1066 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 61 15
        212 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2732 ordered_query4102
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 61 52 15
        149 3 14 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2741 ordered_query3499
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0925_2177 :
    rowColumnCheck integerGrams directData pair0925 2177 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair2177
    2177 pair_query2177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2177
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair2177
      15 40 53 57 0
      0 0 0 0
      pair_query0925.permutations pair_query2177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair2177
        925 2177 65 2 4 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2177
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 53 57 40
        145 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1058 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 57 53 40
        208 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1062 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 57 15
        208 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2733 ordered_query3834
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 53 15
        145 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2737 ordered_query3566
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0926_0237 :
    rowColumnCheck integerGrams directData pair0926 237 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0237
    237 pair_query0237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0237
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0237
      15 41 3 42 0
      0 0 0 0
      pair_query0926.permutations pair_query0237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0237
        926 237 197 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0237
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 42 41
        64 1 13 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 3 41
        133 3 6 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1047 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 42 15
        133 3 11 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2750 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 3 15
        64 1 37 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1483 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0926_0484 :
    rowColumnCheck integerGrams directData pair0926 484 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0484
    484 pair_query0484.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0484
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0484
      15 41 7 43 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0926.permutations pair_query0484.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0484
        926 484 197 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0484
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 43 41
        68 1 33 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 7 41
        129 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 43 15
        129 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2754 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 7 15
        68 1 27 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0926_0540 :
    rowColumnCheck integerGrams directData pair0926 540 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0540
    540 pair_query0540.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0540
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0540
      15 41 8 40 0
      0 0 0 0
      pair_query0926.permutations pair_query0540.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0540
        926 540 197 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0540
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 40 41
        132 2 25 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query2721
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 8 41
        65 2 4 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 40 15
        65 2 19 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2755 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 40 8 15
        132 2 14 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2787 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0926_0597 :
    rowColumnCheck integerGrams directData pair0926 597 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0597
    597 pair_query0597.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0597
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0597
      15 41 9 39 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0926.permutations pair_query0597.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0597
        926 597 197 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0597
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 39 41
        140 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query2654
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 9 41
        73 3 4 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1044 ordered_query0644
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 9 39 15
        73 3 13 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2756 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 39 9 15
        140 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2786 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0926_0653 :
    rowColumnCheck integerGrams directData pair0926 653 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0653
    653 pair_query0653.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0653
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0653
      15 41 10 38 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0926.permutations pair_query0653.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0653
        926 653 197 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0653
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 38 41
        12 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1015 ordered_query2587
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 10 41
        201 3 4 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1043 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 38 15
        201 3 13 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2757 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 38 10 15
        12 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2785 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0926_0708 :
    rowColumnCheck integerGrams directData pair0926 708 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0708
    708 pair_query0708.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0708
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0708
      15 41 11 37 0
      0 0 0 0
      pair_query0926.permutations pair_query0708.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0708
        926 708 197 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0708
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 37 41
        4 1 33 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 11 41
        193 3 2 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1042 ordered_query0778
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 11 37 15
        193 3 13 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2758 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 11 15
        4 1 17 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2784 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0926_0926 :
    rowColumnCheck integerGrams directData pair0926 926 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair0926
    926 pair_query0926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0926
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair0926
      15 41 15 41 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0926.permutations pair_query0926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair0926
        926 926 197 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0926
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 41 41
        0 0 15 41 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 15 41
        197 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query1046
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 15 41 15
        197 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2762 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 15 15
        0 0 41 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2762 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0926_2137 :
    rowColumnCheck integerGrams directData pair0926 2137 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair2137
    2137 pair_query2137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair2137
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair2137
      15 41 50 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0926.permutations pair_query2137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair2137
        926 2137 197 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query2137
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 50 62 41
        81 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1055 ordered_query4195
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 62 50 41
        148 3 6 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1067 ordered_query3391
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 50 62 15
        148 3 17 12 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2797 ordered_query4169
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 62 50 15
        81 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2809 ordered_query3365
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0926_2166 :
    rowColumnCheck integerGrams directData pair0926 2166 = true := by
  apply row_decoded_column integerGrams directData pair0926 pair2166
    2166 pair_query2166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair2166
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0926 pair2166
      15 41 52 60 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0926.permutations pair_query2166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0926 pair2166
        926 2166 197 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0926 pair_query2166
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 52 60 41
        149 3 6 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1057 ordered_query4061
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 60 52 41
        80 2 4 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1065 ordered_query3525
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 52 60 15
        80 2 27 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2799 ordered_query4035
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 60 52 15
        149 3 15 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2807 ordered_query3499
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
