/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch008.coefficient_1696_0713
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1696_0713 :
    rowColumnCheck integerGrams directData pair1696 713 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair0713
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair0713
      33 46 11 42 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1696.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair0713
        1696 713 129 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 42 46
        100 2 13 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2222 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 42 11 46
        229 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2253 ordered_query0783
        mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 11 42 33
        229 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3093 ordered_query2847
        mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 11 33
        100 2 14 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3124 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0396 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1696_0928 :
    rowColumnCheck integerGrams directData pair1696 928 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair0928
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair0928
      33 46 15 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1696.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair0928
        1696 928 129 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 43 46
        96 2 13 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2226 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 43 15 46
        225 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2254 ordered_query1051
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 15 43 33
        225 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3097 ordered_query2914
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 15 33
        96 2 14 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3125 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0396 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1696_1127 :
    rowColumnCheck integerGrams directData pair1696 1127 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair1127
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair1127
      33 46 19 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1696.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair1127
        1696 1127 129 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 44 46
        34 1 33 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2230 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 44 19 46
        163 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2255 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 44 33
        163 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3101 ordered_query2981
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 19 33
        34 1 37 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3126 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1696_1436 :
    rowColumnCheck integerGrams directData pair1696 1436 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair1436
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair1436
      33 46 26 45 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1696.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair1436
        1696 1436 129 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 45 46
        2 1 33 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2237 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 45 26 46
        131 3 6 5 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2256 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 45 33
        131 3 13 12 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3108 ordered_query3048
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 26 33
        2 1 37 23 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3127 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1696_1696 :
    rowColumnCheck integerGrams directData pair1696 1696 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair1696
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair1696
      33 46 33 46 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1696.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair1696
        1696 1696 129 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 46 46
        0 0 33 46 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 46 33 46
        129 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2257 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 46 33
        129 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query3115
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 33 33
        0 0 46 33 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3115 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1696_2081 :
    rowColumnCheck integerGrams directData pair1696 2081 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair2081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair2081
      33 46 47 60 0
      0 0 0 0
      pair_query1696.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair2081
        1696 2081 129 2 7 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 47 60 46
        177 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2258 ordered_query4066
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 60 47 46
        48 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2271 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 60 33
        48 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3129 ordered_query4053
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 60 47 33
        177 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3142 ordered_query3182
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1696_2099 :
    rowColumnCheck integerGrams directData pair1696 2099 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair2099
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair2099
      33 46 48 59 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1696.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair2099
        1696 2099 129 2 7 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 48 59 46
        185 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2259 ordered_query3999
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 59 48 46
        56 3 4 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2270 ordered_query3262
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 48 59 33
        56 3 17 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3130 ordered_query3986
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 59 48 33
        185 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3141 ordered_query3249
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1696_2116 :
    rowColumnCheck integerGrams directData pair1696 2116 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair2116
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair2116
      33 46 49 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1696.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair2116
        1696 2116 129 2 7 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 49 58 46
        57 3 4 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2260 ordered_query3932
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 58 49 46
        184 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2269 ordered_query3329
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 49 58 33
        184 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3131 ordered_query3919
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 58 49 33
        57 3 15 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3140 ordered_query3316
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1696_2132 :
    rowColumnCheck integerGrams directData pair1696 2132 = true := by
  apply row_decoded_column integerGrams directData pair1696 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1696 pair2132
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1696 pair2132
      33 46 50 57 0
      0 0 0 0
      pair_query1696.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1696 pair2132
        1696 2132 129 2 7 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1696 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 50 57 46
        49 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2261 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 57 50 46
        176 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2268 ordered_query3396
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 50 57 33
        176 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3132 ordered_query3852
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 50 33
        49 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3139 ordered_query3383
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1697_0251 :
    rowColumnCheck integerGrams directData pair1697 251 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair0251
    251 pair_query0251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair0251
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair0251
      33 47 3 56 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1697.permutations pair_query0251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair0251
        1697 251 177 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query0251
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 56 47
        32 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2214 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 56 3 47
        145 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2267 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 56 33
        145 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3785
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 3 33
        32 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1697_1138 :
    rowColumnCheck integerGrams directData pair1697 1138 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1138
    1138 pair_query1138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1138
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1138
      33 47 19 55 0
      0 0 0 0
      pair_query1697.permutations pair_query1138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1138
        1697 1138 177 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1138
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 55 47
        34 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 55 19 47
        147 3 6 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2266 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 55 33
        147 3 7 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3168 ordered_query3718
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 19 33
        34 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1697_1445 :
    rowColumnCheck integerGrams directData pair1697 1445 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1445
    1445 pair_query1445.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1445
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1445
      33 47 26 54 0
      0 0 0 0
      pair_query1697.permutations pair_query1445.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1445
        1697 1445 177 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1445
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 54 47
        2 1 33 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 54 26 47
        179 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2265 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 54 33
        179 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query3651
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 26 33
        2 1 8 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1697_1595 :
    rowColumnCheck integerGrams directData pair1697 1595 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1595
    1595 pair_query1595.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1595
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1595
      33 47 30 50 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1697.permutations pair_query1595.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1595
        1697 1595 177 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1595
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 50 47
        128 1 16 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2241 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 50 30 47
        49 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2261 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 50 33
        49 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query3383
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 30 33
        128 1 8 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0326 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1697_1630 :
    rowColumnCheck integerGrams directData pair1697 1630 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1630
    1630 pair_query1630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1630
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1630
      33 47 31 49 0
      0 0 0 0
      pair_query1697.permutations pair_query1630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1630
        1697 1630 177 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1630
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 49 47
        136 1 36 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 49 31 47
        57 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2260 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 49 33
        57 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3180 ordered_query3316
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 31 33
        136 1 8 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1697_1664 :
    rowColumnCheck integerGrams directData pair1697 1664 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1664
    1664 pair_query1664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1664
      33 47 32 48 0
      0 0 0 0
      pair_query1697.permutations pair_query1664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1664
        1697 1664 177 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1664
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 48 47
        8 1 36 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 48 32 47
        185 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2259 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 48 33
        185 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query3249
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 32 33
        8 1 8 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1697_1697 :
    rowColumnCheck integerGrams directData pair1697 1697 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1697
    1697 pair_query1697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1697
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1697
      33 47 33 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1697.permutations pair_query1697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1697
        1697 1697 177 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1697
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 47 47
        0 0 33 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 47 33 47
        177 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2258 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 47 33
        177 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query3182
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 33 33
        0 0 47 33 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3182 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1697_1926 :
    rowColumnCheck integerGrams directData pair1697 1926 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair1926
    1926 pair_query1926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair1926
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair1926
      33 47 40 66 0
      0 0 0 0
      pair_query1697.permutations pair_query1926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair1926
        1697 1926 177 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query1926
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 40 66 47
        33 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2251 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 66 40 47
        144 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2277 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 66 33
        144 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query4455
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 40 33
        33 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3215 ordered_query2713
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1697_2061 :
    rowColumnCheck integerGrams directData pair1697 2061 = true := by
  apply row_decoded_column integerGrams directData pair1697 pair2061
    2061 pair_query2061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1697 pair2061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1697 pair2061
      33 47 46 60 0
      0 0 0 0
      pair_query1697.permutations pair_query2061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1697 pair2061
        1697 2061 177 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1697 pair_query2061
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 46 60 47
        129 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2257 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 60 46 47
        48 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2271 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 60 33
        48 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query4053
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 46 33
        129 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query3115
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1698_0187 :
    rowColumnCheck integerGrams directData pair1698 187 = true := by
  apply row_decoded_column integerGrams directData pair1698 pair0187
    187 pair_query0187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1698 pair0187
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1698 pair0187
      33 48 2 56 0
      0 0 0 0
      pair_query1698.permutations pair_query0187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1698 pair0187
        1698 187 185 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1698 pair_query0187
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 56 48
        40 2 19 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 56 2 48
        145 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2267 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 56 33
        145 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query3785
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 2 33
        40 2 6 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
