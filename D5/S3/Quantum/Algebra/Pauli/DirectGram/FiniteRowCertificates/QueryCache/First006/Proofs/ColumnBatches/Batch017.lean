/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch017.coefficient_0410_0584
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0410_0584 :
    rowColumnCheck integerGrams directData pair0410 584 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0584
    584 pair_query0584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0584
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0584
      6 29 9 26 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0410.permutations pair_query0584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0584
        410 584 238 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0584
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 26 29
        192 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 9 29
        46 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 26 6
        46 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 9 6
        192 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0410_0638 :
    rowColumnCheck integerGrams directData pair0410 638 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0638
    638 pair_query0638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0638
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0638
      6 29 10 23 0
      0 0 0 0
      pair_query0410.permutations pair_query0638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0638
        410 638 238 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0638
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 23 29
        64 1 32 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 10 29
        174 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 23 6
        174 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 10 6
        64 1 15 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0622 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0410_0695 :
    rowColumnCheck integerGrams directData pair0410 695 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0695
    695 pair_query0695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0695
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0695
      6 29 11 24 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0410.permutations pair_query0695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0695
        410 695 238 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0695
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 24 29
        72 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 11 29
        166 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0766
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 11 24 6
        166 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1954 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 11 6
        72 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1967 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0410_0860 :
    rowColumnCheck integerGrams directData pair0410 860 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0860
    860 pair_query0860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0860
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0860
      6 29 14 27 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0410.permutations pair_query0860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0860
        410 860 238 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0860
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 27 29
        68 1 22 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 14 29
        170 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0967
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 14 27 6
        170 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1957 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 14 6
        68 1 35 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1432 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0410_1070 :
    rowColumnCheck integerGrams directData pair0410 1070 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair1070
    1070 pair_query1070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair1070
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair1070
      6 29 18 35 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0410.permutations pair_query1070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair1070
        410 1070 238 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query1070
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 35 29
        6 2 3 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 18 29
        232 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 35 6
        232 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 18 6
        6 2 23 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0410_1208 :
    rowColumnCheck integerGrams directData pair0410 1208 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair1208
    1208 pair_query1208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair1208
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair1208
      6 29 21 32 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0410.permutations pair_query1208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair1208
        410 1208 238 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query1208
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 32 29
        202 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 21 29
        36 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 32 6
        36 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1964 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 21 6
        202 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1975 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0411_0165 :
    rowColumnCheck integerGrams directData pair0411 165 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0165
    165 pair_query0165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0165
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0165
      6 30 2 34 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0411.permutations pair_query0165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0165
        411 165 172 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0165
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 34 30
        4 1 12 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 2 30
        168 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 34 6
        168 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 2 6
        4 1 6 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0242 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0411_0290 :
    rowColumnCheck integerGrams directData pair0411 290 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0290
    290 pair_query0290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0290
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0290
      6 30 4 32 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0411.permutations pair_query0290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0290
        411 290 172 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0290
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 32 30
        136 1 11 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 4 30
        36 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 32 6
        36 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 4 6
        136 1 6 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0241 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0411_0353 :
    rowColumnCheck integerGrams directData pair0411 353 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0353
    353 pair_query0353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0353
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0353
      6 30 5 33 0
      0 0 0 0
      pair_query0411.permutations pair_query0353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0353
        411 353 172 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0353
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 33 30
        128 1 21 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0856 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 5 30
        44 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 33 6
        44 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2015 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 5 6
        128 1 6 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_0411 :
    rowColumnCheck integerGrams directData pair0411 411 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0411
    411 pair_query0411.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0411
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0411
      6 30 6 30 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0411.permutations pair_query0411.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0411
        411 411 172 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0411
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 30 30
        0 0 6 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 6 30
        172 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 30 6
        172 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2016 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 6 6
        0 0 30 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2016 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0411_0472 :
    rowColumnCheck integerGrams directData pair0411 472 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0472
    472 pair_query0472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0472
      6 30 7 31 0
      0 0 0 0
      pair_query0411.permutations pair_query0472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0472
        411 472 172 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0472
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 31 30
        8 1 21 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0856 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 7 30
        164 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 31 6
        164 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2017 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 7 6
        8 1 6 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_0651 :
    rowColumnCheck integerGrams directData pair0411 651 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0651
    651 pair_query0651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0651
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0651
      6 30 10 36 0
      0 0 0 0
      pair_query0411.permutations pair_query0651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0651
        411 651 172 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0651
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 36 30
        64 1 32 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 10 30
        236 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 36 6
        236 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2020 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 10 6
        64 1 6 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_0868 :
    rowColumnCheck integerGrams directData pair0411 868 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0868
    868 pair_query0868.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0868
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0868
      6 30 14 35 0
      0 0 0 0
      pair_query0411.permutations pair_query0868.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0868
        411 868 172 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0868
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 35 30
        68 1 22 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0896 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 14 30
        232 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 35 6
        232 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 14 6
        68 1 6 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_1062 :
    rowColumnCheck integerGrams directData pair0411 1062 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair1062
    1062 pair_query1062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair1062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair1062
      6 30 18 27 0
      0 0 0 0
      pair_query0411.permutations pair_query1062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair1062
        411 1062 172 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query1062
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 27 30
        6 2 3 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 18 30
        170 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 27 6
        170 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 18 6
        6 2 24 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_1155 :
    rowColumnCheck integerGrams directData pair0411 1155 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair1155
    1155 pair_query1155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair1155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair1155
      6 30 20 25 0
      0 0 0 0
      pair_query0411.permutations pair_query1155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair1155
        411 1155 172 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query1155
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 25 30
        138 2 2 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 20 30
        38 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 25 6
        38 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 20 6
        138 2 24 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0229 :
    rowColumnCheck integerGrams directData pair0412 229 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0229
    229 pair_query0229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0229
      6 31 3 34 0
      0 0 0 0
      pair_query0412.permutations pair_query0229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0229
        412 229 164 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0229
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 34 31
        12 2 18 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 3 31
        168 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 34 6
        168 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 3 6
        12 2 4 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2111 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0291 :
    rowColumnCheck integerGrams directData pair0412 291 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0291
    291 pair_query0291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0291
      6 31 4 33 0
      0 0 0 0
      pair_query0412.permutations pair_query0291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0291
        412 291 164 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0291
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 33 31
        136 1 11 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 4 31
        44 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 33 6
        44 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2081 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 4 6
        136 1 26 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1041 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0352 :
    rowColumnCheck integerGrams directData pair0412 352 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0352
    352 pair_query0352.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0352
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0352
      6 31 5 32 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0412.permutations pair_query0352.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0352
        412 352 164 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0352
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 32 31
        128 1 21 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0866 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 5 31
        36 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 32 6
        36 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2082 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 5 6
        128 1 36 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2109 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1471 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0412_0412 :
    rowColumnCheck integerGrams directData pair0412 412 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0412
    412 pair_query0412.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0412
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0412
      6 31 6 31 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0412.permutations pair_query0412.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0412
        412 412 164 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0412
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 31 31
        0 0 6 31 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 6 31
        164 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 31 6
        164 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 6 6
        0 0 31 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2083 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
