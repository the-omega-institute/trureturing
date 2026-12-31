/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch015.coefficient_1354_1354
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1354_1354 :
    rowColumnCheck integerGrams directData pair1354 1354 = true := by
  apply row_decoded_column integerGrams directData pair1354 pair1354
    1354 pair_query1354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1354 pair1354
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1354 pair1354
      24 46 24 46 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1354.permutations pair_query1354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1354 pair1354
        1354 1354 11 3 5 5 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1354 pair_query1354
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 46 46
        0 0 24 46 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 46 24 46
        11 3 5 5 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1654 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 46 24
        11 3 13 13 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3106 ordered_query3106
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 24 24
        0 0 46 24 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3106 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1354_1626 :
    rowColumnCheck integerGrams directData pair1354 1626 = true := by
  apply row_decoded_column integerGrams directData pair1354 pair1626
    1626 pair_query1626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1354 pair1626
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1354 pair1626
      24 46 31 45 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1354.permutations pair_query1626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1354 pair1626
        1354 1626 11 3 5 6 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1354 pair_query1626
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 45 46
        2 1 21 27 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0867 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 31 46
        9 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1653 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 45 24
        9 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3113 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 31 24
        2 1 37 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1511 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1354_2104 :
    rowColumnCheck integerGrams directData pair1354 2104 = true := by
  apply row_decoded_column integerGrams directData pair1354 pair2104
    2104 pair_query2104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1354 pair2104
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1354 pair2104
      24 46 48 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1354.permutations pair_query2104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1354 pair2104
        1354 2104 11 3 5 7 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1354 pair_query2104
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 64 46
        51 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1656 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 64 48 46
        56 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1672 ordered_query3262
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 48 64 24
        56 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3130 ordered_query4312
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 48 24
        51 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3146 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1354_2191 :
    rowColumnCheck integerGrams directData pair1354 2191 = true := by
  apply row_decoded_column integerGrams directData pair1354 pair2191
    2191 pair_query2191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1354 pair2191
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1354 pair2191
      24 46 54 58 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1354.permutations pair_query2191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1354 pair2191
        1354 2191 11 3 5 8 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1354 pair_query2191
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 54 58 46
        57 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1662 ordered_query3932
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 54 46
        50 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1666 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 58 24
        50 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 58 54 24
        57 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3140 ordered_query3642
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1355_0121 :
    rowColumnCheck integerGrams directData pair1355 121 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair0121
    121 pair_query0121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair0121
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair0121
      24 47 1 55 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1355.permutations pair_query0121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair0121
        1355 121 59 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query0121
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 55 47
        34 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1609 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 1 47
        25 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1663 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 55 24
        25 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 1 24
        34 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1355_1042 :
    rowColumnCheck integerGrams directData pair1355 1042 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1042
    1042 pair_query1042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1042
      24 47 17 56 0
      0 0 0 0
      pair_query1355.permutations pair_query1042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1042
        1355 1042 59 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1042
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 56 47
        32 1 21 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 56 17 47
        27 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1664 ordered_query1186
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 17 56 24
        27 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3166 ordered_query3776
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 17 24
        32 1 8 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1355_1313 :
    rowColumnCheck integerGrams directData pair1355 1313 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1313
    1313 pair_query1313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1313
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1313
      24 47 23 48 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1355.permutations pair_query1313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1313
        1355 1313 59 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1313
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 48 47
        8 1 15 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 23 47
        51 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1656 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 48 24
        51 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 23 24
        8 1 8 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0325 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1355_1355 :
    rowColumnCheck integerGrams directData pair1355 1355 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1355
    1355 pair_query1355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1355
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1355
      24 47 24 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1355.permutations pair_query1355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1355
        1355 1355 59 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1355
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 47 47
        0 0 24 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 47 24 47
        59 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1655 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 47 24
        59 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query3173
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 24 24
        0 0 47 24 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3173 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1355_1400 :
    rowColumnCheck integerGrams directData pair1355 1400 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1400
    1400 pair_query1400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1400
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1400
      24 47 25 50 0
      0 0 0 0
      pair_query1355.permutations pair_query1400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1400
        1355 1400 59 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1400
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 50 47
        128 1 35 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 50 25 47
        187 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1658 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 50 24
        187 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3374
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 25 24
        128 1 8 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1355_1440 :
    rowColumnCheck integerGrams directData pair1355 1440 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1440
    1440 pair_query1440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1440
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1440
      24 47 26 49 0
      0 0 0 0
      pair_query1355.permutations pair_query1440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1440
        1355 1440 59 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1440
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 49 47
        136 1 25 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 49 26 47
        179 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1657 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 49 24
        179 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query3307
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 26 24
        136 1 8 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1355_1635 :
    rowColumnCheck integerGrams directData pair1355 1635 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1635
    1635 pair_query1635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1635
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1635
      24 47 31 54 0
      0 0 0 0
      pair_query1355.permutations pair_query1635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1635
        1355 1635 59 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1635
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 54 47
        2 1 21 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 54 31 47
        57 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1662 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 54 24
        57 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3180 ordered_query3642
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 31 24
        2 1 8 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1355_1870 :
    rowColumnCheck integerGrams directData pair1355 1870 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair1870
    1870 pair_query1870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair1870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair1870
      24 47 38 65 0
      0 0 0 0
      pair_query1355.permutations pair_query1870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair1870
        1355 1870 59 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query1870
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 38 65 47
        35 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1646 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 38 47
        24 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1673 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 65 24
        24 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 38 24
        35 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query2570
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1355_2038 :
    rowColumnCheck integerGrams directData pair1355 2038 = true := by
  apply row_decoded_column integerGrams directData pair1355 pair2038
    2038 pair_query2038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1355 pair2038
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1355 pair2038
      24 47 45 58 0
      0 0 0 0
      pair_query1355.permutations pair_query2038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1355 pair2038
        1355 2038 59 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1355 pair_query2038
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 58 47
        9 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1653 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 45 47
        50 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1666 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 58 24
        50 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 45 24
        9 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1356_0055 :
    rowColumnCheck integerGrams directData pair1356 55 = true := by
  apply row_decoded_column integerGrams directData pair1356 pair0055
    55 pair_query0055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1356 pair0055
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1356 pair0055
      24 48 0 55 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1356.permutations pair_query0055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1356 pair0055
        1356 55 51 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1356 pair_query0055
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 55 48
        42 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1608 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 0 48
        25 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1663 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 55 24
        25 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3216 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 0 24
        42 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3271 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1356_0992 :
    rowColumnCheck integerGrams directData pair1356 992 = true := by
  apply row_decoded_column integerGrams directData pair1356 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1356 pair0992
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1356 pair0992
      24 48 16 56 0
      0 0 0 0
      pair_query1356.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1356 pair0992
        1356 992 51 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1356 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 56 48
        40 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 56 16 48
        27 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1664 ordered_query1120
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 16 56 24
        27 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3232 ordered_query3776
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 16 24
        40 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1356_1312 :
    rowColumnCheck integerGrams directData pair1356 1312 = true := by
  apply row_decoded_column integerGrams directData pair1356 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1356 pair1312
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1356 pair1312
      24 48 23 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1356.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1356 pair1312
        1356 1312 51 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1356 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 47 48
        8 1 15 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 47 23 48
        59 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1655 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 47 24
        59 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3173
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 23 24
        8 1 18 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0725 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1356_1356 :
    rowColumnCheck integerGrams directData pair1356 1356 = true := by
  apply row_decoded_column integerGrams directData pair1356 pair1356
    1356 pair_query1356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1356 pair1356
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1356 pair1356
      24 48 24 48 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1356.permutations pair_query1356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1356 pair1356
        1356 1356 51 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1356 pair_query1356
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 48 48
        0 0 24 48 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 24 48
        51 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1656 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 48 24
        51 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 24 24
        0 0 48 24 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3240 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1356_1399 :
    rowColumnCheck integerGrams directData pair1356 1399 = true := by
  apply row_decoded_column integerGrams directData pair1356 pair1399
    1399 pair_query1399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1356 pair1399
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1356 pair1399
      24 48 25 49 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1356.permutations pair_query1399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1356 pair1399
        1356 1399 51 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1356 pair_query1399
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 49 48
        128 1 35 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 49 25 48
        179 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1657 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 49 24
        179 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3241 ordered_query3307
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 25 24
        128 1 38 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3265 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1545 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1356_1441 :
    rowColumnCheck integerGrams directData pair1356 1441 = true := by
  apply row_decoded_column integerGrams directData pair1356 pair1441
    1441 pair_query1441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1356 pair1441
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1356 pair1441
      24 48 26 50 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1356.permutations pair_query1441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1356 pair1441
        1356 1441 51 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1356 pair_query1441
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 50 48
        136 1 25 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 50 26 48
        187 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1658 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 50 24
        187 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3242 ordered_query3374
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 26 24
        136 1 28 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3266 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1155 (by decide +kernel))
  · exact scalar063_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
