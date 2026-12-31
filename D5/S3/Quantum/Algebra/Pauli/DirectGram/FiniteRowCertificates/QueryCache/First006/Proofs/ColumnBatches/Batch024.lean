/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch024
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch024.coefficient_0422_2133
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0422_2133 :
    rowColumnCheck integerGrams directData pair0422 2133 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2133
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair2133
      6 41 50 58 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0422.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair2133
        422 2133 137 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 58 41
        29 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3927
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 50 41
        148 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0460 ordered_query3391
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 50 58 6
        148 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2797 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 58 50 6
        29 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2805 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0423_0174 :
    rowColumnCheck integerGrams directData pair0423 174 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0174
    174 pair_query0174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0174
      6 42 2 43 0
      0 0 0 0
      pair_query0423.permutations pair_query0174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0174
        423 174 201 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0174
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 43 42
        4 1 12 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 2 42
        205 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 43 6
        205 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 2 6
        4 1 27 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1082 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0423_0423 :
    rowColumnCheck integerGrams directData pair0423 423 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0423
    423 pair_query0423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0423
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0423
      6 42 6 42 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0423.permutations pair_query0423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0423
        423 423 201 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0423
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 42 42
        0 0 6 42 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 6 42
        201 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 42 6
        201 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 6 6
        0 0 42 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2820 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0423_0656 :
    rowColumnCheck integerGrams directData pair0423 656 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0656
    656 pair_query0656.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0656
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0656
      6 42 10 41 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0423.permutations pair_query0656.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0656
        423 656 201 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0656
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 41 42
        64 1 32 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 10 42
        137 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 41 6
        137 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2824 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 10 6
        64 1 27 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1102 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0423_0765 :
    rowColumnCheck integerGrams directData pair0423 765 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0765
    765 pair_query0765.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0765
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0765
      6 42 12 39 0
      0 0 0 0
      pair_query0423.permutations pair_query0765.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0765
        423 765 201 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0765
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 39 42
        204 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 12 42
        5 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 39 6
        5 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 12 6
        204 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2853 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0423_0820 :
    rowColumnCheck integerGrams directData pair0423 820 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0820
    820 pair_query0820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0820
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0820
      6 42 13 40 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0423.permutations pair_query0820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0820
        423 820 201 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0820
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 40 42
        196 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 13 42
        13 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 40 6
        13 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2827 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 13 6
        196 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2854 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0423_0870 :
    rowColumnCheck integerGrams directData pair0423 870 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0870
    870 pair_query0870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0870
      6 42 14 37 0
      0 0 0 0
      pair_query0423.permutations pair_query0870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0870
        423 870 201 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0870
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 37 42
        68 1 22 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 14 42
        141 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 37 6
        141 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 14 6
        68 1 17 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0712 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0423_0923 :
    rowColumnCheck integerGrams directData pair0423 923 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0923
    923 pair_query0923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0923
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0923
      6 42 15 38 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0423.permutations pair_query0923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0923
        423 923 201 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0923
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 38 42
        76 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 15 42
        133 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 38 6
        133 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 15 6
        76 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2852 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0423_2121 :
    rowColumnCheck integerGrams directData pair0423 2121 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair2121
    2121 pair_query2121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair2121
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair2121
      6 42 49 63 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0423.permutations pair_query2121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair2121
        423 2121 201 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query2121
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 63 42
        21 2 3 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 49 42
        220 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query3325
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 49 63 6
        220 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2863 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 49 6
        21 2 22 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0423_2179 :
    rowColumnCheck integerGrams directData pair0423 2179 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair2179
    2179 pair_query2179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair2179
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair2179
      6 42 53 59 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0423.permutations pair_query2179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair2179
        423 2179 201 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query2179
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 59 42
        221 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3995
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 53 42
        20 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 59 6
        20 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2867 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 59 53 6
        221 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2873 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0424_0173 :
    rowColumnCheck integerGrams directData pair0424 173 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0173
    173 pair_query0173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0173
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0173
      6 43 2 42 0
      0 0 0 0
      pair_query0424.permutations pair_query0173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0173
        424 173 205 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0173
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 42 43
        4 1 12 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 2 43
        201 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0177
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 2 42 6
        201 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2883 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 2 6
        4 1 37 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1482 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0424_0424 :
    rowColumnCheck integerGrams directData pair0424 424 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0424
    424 pair_query0424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0424
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0424
      6 43 6 43 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0424.permutations pair_query0424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0424
        424 424 205 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0424
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 43 43
        0 0 6 43 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 6 43
        205 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0445
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 6 43 6
        205 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2887 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 6 6
        0 0 43 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2887 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0424_0539 :
    rowColumnCheck integerGrams directData pair0424 539 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0539
    539 pair_query0539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0539
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0539
      6 43 8 39 0
      0 0 0 0
      pair_query0424.permutations pair_query0539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0539
        424 539 205 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0539
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 39 43
        200 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 8 43
        5 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 39 6
        5 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 8 6
        200 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0424_0598 :
    rowColumnCheck integerGrams directData pair0424 598 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0598
    598 pair_query0598.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0598
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0598
      6 43 9 40 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0424.permutations pair_query0598.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0598
        424 598 205 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0598
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 40 43
        192 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 9 43
        13 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0646
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 9 40 6
        13 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2890 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 9 6
        192 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0424_0652 :
    rowColumnCheck integerGrams directData pair0424 652 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0652
    652 pair_query0652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0652
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0652
      6 43 10 37 0
      0 0 0 0
      pair_query0424.permutations pair_query0652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0652
        424 652 205 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0652
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 37 43
        64 1 32 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 10 43
        141 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 37 6
        141 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2891 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 10 6
        64 1 17 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0702 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0424_0709 :
    rowColumnCheck integerGrams directData pair0424 709 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0709
    709 pair_query0709.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0709
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0709
      6 43 11 38 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0424.permutations pair_query0709.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0709
        424 709 205 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0709
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 38 43
        72 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 11 43
        133 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 38 6
        133 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2892 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 11 6
        72 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2919 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0424_0874 :
    rowColumnCheck integerGrams directData pair0424 874 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0874
    874 pair_query0874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0874
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0874
      6 43 14 41 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0424.permutations pair_query0874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0874
        424 874 205 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0874
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 41 43
        68 1 22 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 14 43
        137 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 41 6
        137 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2895 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 14 6
        68 1 37 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1512 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0424_2120 :
    rowColumnCheck integerGrams directData pair0424 2120 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair2120
    2120 pair_query2120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair2120
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair2120
      6 43 49 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0424.permutations pair_query2120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair2120
        424 2120 205 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query2120
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 62 43
        21 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 49 43
        216 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3326
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 49 62 6
        216 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2930 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 49 6
        21 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2943 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0424_2165 :
    rowColumnCheck integerGrams directData pair0424 2165 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair2165
    2165 pair_query2165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair2165
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair2165
      6 43 52 59 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0424.permutations pair_query2165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair2165
        424 2165 205 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query2165
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 59 43
        217 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 52 43
        20 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 59 6
        20 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 52 6
        217 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2940 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
