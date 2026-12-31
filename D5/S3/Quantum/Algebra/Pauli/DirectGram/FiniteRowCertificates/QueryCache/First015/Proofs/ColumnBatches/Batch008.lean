/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch008.coefficient_0912_0470
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0912_0470 :
    rowColumnCheck integerGrams directData pair0912 470 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair0470
    470 pair_query0470.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0470
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair0470
      15 27 7 29 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0912.permutations pair_query0470.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair0470
        912 470 230 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0470
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 29 27
        68 1 33 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 7 27
        162 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 29 15
        162 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1816 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 7 15
        68 1 25 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1023 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0912_0526 :
    rowColumnCheck integerGrams directData pair0912 526 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair0526
    526 pair_query0526.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0526
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair0526
      15 27 8 26 0
      0 0 0 0
      pair_query0912.permutations pair_query0526.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair0526
        912 526 230 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0526
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 26 27
        132 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 8 27
        98 2 4 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 26 15
        98 2 19 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 8 15
        132 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0912_0583 :
    rowColumnCheck integerGrams directData pair0912 583 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair0583
    583 pair_query0583.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0583
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair0583
      15 27 9 25 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0912.permutations pair_query0583.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair0583
        912 583 230 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0583
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 25 27
        140 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 9 27
        106 3 4 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1030 ordered_query0630
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 9 25 15
        106 3 13 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1818 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 9 15
        140 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0912_0639 :
    rowColumnCheck integerGrams directData pair0912 639 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair0639
    639 pair_query0639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0639
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair0639
      15 27 10 24 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0912.permutations pair_query0639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair0639
        912 639 230 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0639
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 24 27
        12 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1015 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 10 27
        234 3 4 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1029 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 24 15
        234 3 13 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1819 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 10 15
        12 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0912_0694 :
    rowColumnCheck integerGrams directData pair0912 694 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair0694
    694 pair_query0694.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0694
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair0694
      15 27 11 23 0
      0 0 0 0
      pair_query0912.permutations pair_query0694.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair0694
        912 694 230 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0694
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 23 27
        4 1 33 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 11 27
        226 3 2 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1028 ordered_query0764
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 11 23 15
        226 3 13 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1820 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 11 15
        4 1 15 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0623 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0912_0912 :
    rowColumnCheck integerGrams directData pair0912 912 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair0912
    912 pair_query0912.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair0912
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair0912
      15 27 15 27 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0912.permutations pair_query0912.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair0912
        912 912 230 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query0912
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 27 27
        0 0 15 27 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 15 27
        230 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 27 15
        230 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1824 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 15 15
        0 0 27 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1824 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0912_1118 :
    rowColumnCheck integerGrams directData pair0912 1118 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair1118
    1118 pair_query1118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair1118
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair1118
      15 27 19 35 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0912.permutations pair_query1118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair1118
        912 1118 230 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query1118
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 35 27
        66 2 4 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1024 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 35 19 27
        164 3 6 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1040 ordered_query1300
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 19 35 15
        164 3 15 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1828 ordered_query2360
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 19 15
        66 2 23 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1844 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0912_1209 :
    rowColumnCheck integerGrams directData pair0912 1209 = true := by
  apply row_decoded_column integerGrams directData pair0912 pair1209
    1209 pair_query1209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0912 pair1209
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0912 pair1209
      15 27 21 33 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0912.permutations pair_query1209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0912 pair1209
        912 1209 230 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0912 pair_query1209
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 33 27
        134 3 6 16 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1026 ordered_query2238
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 21 27
        96 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1038 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 33 15
        96 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 33 21 15
        134 3 15 12 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1842 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0913_0222 :
    rowColumnCheck integerGrams directData pair0913 222 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0222
    222 pair_query0222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0222
      15 28 3 27 0
      0 0 0 0
      pair_query0913.permutations pair_query0222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0222
        913 222 166 3 6 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0222
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 27 28
        64 1 13 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 3 28
        230 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query0229
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 3 27 15
        230 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1879 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 3 15
        64 1 25 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1003 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0913_0284 :
    rowColumnCheck integerGrams directData pair0913 284 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0284
    284 pair_query0284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0284
      15 28 4 26 0
      0 0 0 0
      pair_query0913.permutations pair_query0284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0284
        913 284 166 3 6 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0284
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 26 28
        196 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 4 28
        98 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query0296
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 4 26 15
        98 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1880 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 4 15
        196 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0913_0345 :
    rowColumnCheck integerGrams directData pair0913 345 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0345
    345 pair_query0345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0345
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0345
      15 28 5 25 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0913.permutations pair_query0345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0345
        913 345 166 3 6 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0345
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 25 28
        204 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1010 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 5 28
        106 3 4 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1030 ordered_query0363
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 5 25 15
        106 3 12 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1881 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 5 15
        204 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0913_0405 :
    rowColumnCheck integerGrams directData pair0913 405 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0405
    405 pair_query0405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0405
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0405
      15 28 6 24 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0913.permutations pair_query0405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0405
        913 405 166 3 6 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0405
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 24 28
        76 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 6 28
        234 3 4 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1029 ordered_query0430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 6 24 15
        234 3 12 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1882 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 6 15
        76 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0913_0464 :
    rowColumnCheck integerGrams directData pair0913 464 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0464
    464 pair_query0464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0464
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0464
      15 28 7 23 0
      0 0 0 0
      pair_query0913.permutations pair_query0464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0464
        913 464 166 3 6 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0464
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 23 28
        68 1 33 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 7 28
        226 3 2 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1028 ordered_query0497
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 7 23 15
        226 3 12 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1883 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 7 15
        68 1 15 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0623 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0913_0700 :
    rowColumnCheck integerGrams directData pair0913 700 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0700
    700 pair_query0700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0700
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0700
      15 28 11 29 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0913.permutations pair_query0700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0700
        913 700 166 3 6 5 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0700
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 29 28
        4 1 33 35 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 11 28
        162 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query0765
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 11 29 15
        162 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1887 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 11 15
        4 1 25 23 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1023 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0913_0913 :
    rowColumnCheck integerGrams directData pair0913 913 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair0913
    913 pair_query0913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair0913
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair0913
      15 28 15 28 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0913.permutations pair_query0913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair0913
        913 913 166 3 6 6 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query0913
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 28 28
        0 0 15 28 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 28 15 28
        166 3 6 6 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1033 ordered_query1033
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 15 28 15
        166 3 12 12 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1891 ordered_query1891
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 15 15
        0 0 28 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1891 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0913_1117 :
    rowColumnCheck integerGrams directData pair0913 1117 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair1117
    1117 pair_query1117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair1117
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair1117
      15 28 19 34 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0913.permutations pair_query1117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair1117
        913 1117 166 3 6 7 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query1117
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 34 28
        66 2 4 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query2306
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 34 19 28
        228 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1039 ordered_query1301
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 19 34 15
        228 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1895 ordered_query2293
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 34 19 15
        66 2 22 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1910 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0913_1163 :
    rowColumnCheck integerGrams directData pair0913 1163 = true := by
  apply row_decoded_column integerGrams directData pair0913 pair1163
    1163 pair_query1163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0913 pair1163
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0913 pair1163
      15 28 20 33 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0913.permutations pair_query1163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0913 pair1163
        913 1163 166 3 6 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0913 pair_query1163
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 33 28
        198 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1025 ordered_query2239
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 20 28
        96 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1038 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 33 15
        96 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1896 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 33 20 15
        198 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1909 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0914_0026 :
    rowColumnCheck integerGrams directData pair0914 26 = true := by
  apply row_decoded_column integerGrams directData pair0914 pair0026
    26 pair_query0026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0026
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0914 pair0026
      15 29 0 26 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0914.permutations pair_query0026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0914 pair0026
        914 26 162 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0026
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 26 29
        192 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1005 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 0 29
        98 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1031 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 26 15
        98 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1943 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 0 15
        192 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0914_0091 :
    rowColumnCheck integerGrams directData pair0914 91 = true := by
  apply row_decoded_column integerGrams directData pair0914 pair0091
    91 pair_query0091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0914 pair0091
      15 29 1 25 0
      0 0 0 0
      pair_query0914.permutations pair_query0091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0914 pair0091
        914 91 162 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0091
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 25 29
        200 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 1 29
        106 3 4 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1030 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 25 15
        106 3 11 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1944 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 1 15
        200 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0914_0155 :
    rowColumnCheck integerGrams directData pair0914 155 = true := by
  apply row_decoded_column integerGrams directData pair0914 pair0155
    155 pair_query0155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0914 pair0155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0914 pair0155
      15 29 2 24 0
      0 0 0 0
      pair_query0914.permutations pair_query0155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0914 pair0155
        914 155 162 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0914 pair_query0155
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 24 29
        72 2 19 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1007 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 2 29
        234 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1029 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 24 15
        234 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 2 15
        72 2 12 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1967 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
