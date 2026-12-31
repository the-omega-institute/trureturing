/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch006.coefficient_1985_0839
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1985_0839 :
    rowColumnCheck integerGrams directData pair1985 839 = true := by
  apply row_decoded_column integerGrams directData pair1985 pair0839
    839 pair_query0839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0839
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1985 pair0839
      43 50 13 59 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1985.permutations pair_query0839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1985 pair0839
        1985 839 208 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0839
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 13 59 50
        9 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2894 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 13 50
        217 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2940 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 59 43
        217 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3363 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 13 43
        9 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query0914
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1985_0891 :
    rowColumnCheck integerGrams directData pair1985 891 = true := by
  apply row_decoded_column integerGrams directData pair1985 pair0891
    891 pair_query0891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0891
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1985 pair0891
      43 50 14 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1985.permutations pair_query0891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1985 pair0891
        1985 891 208 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0891
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 58 50
        137 2 13 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2895 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 58 14 50
        89 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2939 ordered_query0988
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 14 58 43
        89 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3364 ordered_query3929
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 14 43
        137 2 23 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1985_0942 :
    rowColumnCheck integerGrams directData pair1985 942 = true := by
  apply row_decoded_column integerGrams directData pair1985 pair0942
    942 pair_query0942.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0942
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1985 pair0942
      43 50 15 57 0
      0 0 0 0
      pair_query1985.permutations pair_query0942.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1985 pair0942
        1985 942 208 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0942
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 57 50
        129 2 13 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2896 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 15 50
        81 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 57 43
        81 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3365 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 15 43
        129 2 21 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1985_1913 :
    rowColumnCheck integerGrams directData pair1985 1913 = true := by
  apply row_decoded_column integerGrams directData pair1985 pair1913
    1913 pair_query1913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair1913
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1985 pair1913
      43 50 40 53 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1985.permutations pair_query1913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1985 pair1913
        1985 1913 208 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1985 pair_query1913
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 53 50
        192 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 40 50
        16 1 36 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 53 43
        16 1 23 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 40 43
        192 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1985_1985 :
    rowColumnCheck integerGrams directData pair1985 1985 = true := by
  apply row_decoded_column integerGrams directData pair1985 pair1985
    1985 pair_query1985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair1985
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1985 pair1985
      43 50 43 50 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1985.permutations pair_query1985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1985 pair1985
        1985 1985 208 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1985 pair_query1985
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 50 50
        0 0 43 50 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2931 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 50 43 50
        208 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2931 ordered_query2931
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 43 50 43
        208 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3393 ordered_query3393
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 43 43
        0 0 50 43 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3393 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1986_0062 :
    rowColumnCheck integerGrams directData pair1986 62 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0062
    62 pair_query0062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0062
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0062
      43 51 0 62 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1986.permutations pair_query0062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0062
        1986 62 84 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0062
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 62 51
        65 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2881 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 0 51
        21 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2943 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 62 43
        21 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3417 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 0 43
        65 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3479 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1986_0321 :
    rowColumnCheck integerGrams directData pair1986 321 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0321
    321 pair_query0321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0321
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0321
      43 51 4 63 0
      0 0 0 0
      pair_query1986.permutations pair_query0321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0321
        1986 321 84 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0321
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 63 51
        69 2 19 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query4272
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 4 51
        17 1 26 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 63 43
        17 1 14 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 63 4 43
        69 2 22 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3480 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1986_0557 :
    rowColumnCheck integerGrams directData pair1986 557 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0557
    557 pair_query0557.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0557
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0557
      43 51 8 57 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1986.permutations pair_query0557.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0557
        1986 557 84 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0557
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 57 51
        5 2 19 24 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2889 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 8 51
        81 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2938 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 57 43
        81 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3425 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 8 43
        5 2 21 8 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3474 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1986_0616 :
    rowColumnCheck integerGrams directData pair1986 616 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0616
    616 pair_query0616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0616
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0616
      43 51 9 58 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1986.permutations pair_query0616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0616
        1986 616 84 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0616
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 9 58 51
        13 3 13 16 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2890 ordered_query3937
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 58 9 51
        89 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2939 ordered_query0654
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 9 58 43
        89 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3426 ordered_query3929
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 58 9 43
        13 3 15 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3475 ordered_query0646
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1986_0674 :
    rowColumnCheck integerGrams directData pair1986 674 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0674
    674 pair_query0674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0674
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0674
      43 51 10 59 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1986.permutations pair_query0674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0674
        1986 674 84 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0674
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 59 51
        141 3 13 16 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2891 ordered_query4004
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 10 51
        217 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2940 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 59 43
        217 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3427 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 59 10 43
        141 3 15 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3476 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1986_0731 :
    rowColumnCheck integerGrams directData pair1986 731 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0731
    731 pair_query0731.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0731
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0731
      43 51 11 60 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1986.permutations pair_query0731.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0731
        1986 731 84 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0731
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 60 51
        133 3 13 16 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2892 ordered_query4071
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 60 11 51
        209 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2941 ordered_query0788
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 11 60 43
        209 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3428 ordered_query4063
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 60 11 43
        133 3 15 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3477 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1986_0787 :
    rowColumnCheck integerGrams directData pair1986 787 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair0787
    787 pair_query0787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0787
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair0787
      43 51 12 61 0
      0 0 0 0
      pair_query1986.permutations pair_query0787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair0787
        1986 787 84 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0787
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 61 51
        1 1 16 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2893 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 12 51
        85 2 23 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 61 43
        85 2 18 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 12 43
        1 1 24 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1986_1240 :
    rowColumnCheck integerGrams directData pair1986 1240 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1240
    1240 pair_query1240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1240
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1240
      43 51 21 64 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1986.permutations pair_query1240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1240
        1986 1240 84 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1240
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 21 64 51
        7 3 10 17 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2902 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 64 21 51
        83 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2945 ordered_query1458
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 21 64 43
        83 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3438 ordered_query4331
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 21 43
        7 3 14 3 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3481 ordered_query1450
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1986_1535 :
    rowColumnCheck integerGrams directData pair1986 1535 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1535
    1535 pair_query1535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1535
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1535
      43 51 28 65 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1986.permutations pair_query1535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1535
        1986 1535 84 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1535
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 28 65 51
        39 3 10 17 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2909 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 65 28 51
        115 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2946 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 65 43
        115 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3445 ordered_query4398
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 28 43
        39 3 14 3 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3482 ordered_query1919
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1986_1781 :
    rowColumnCheck integerGrams directData pair1986 1781 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1781
    1781 pair_query1781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1781
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1781
      43 51 35 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1986.permutations pair_query1781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1781
        1986 1781 84 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1781
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 35 66 51
        37 3 10 17 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2916 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 66 35 51
        113 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2947 ordered_query2396
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 35 66 43
        113 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3452 ordered_query4465
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 35 43
        37 3 14 3 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3483 ordered_query2388
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1986_1828 :
    rowColumnCheck integerGrams directData pair1986 1828 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1828
    1828 pair_query1828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1828
      43 51 37 52 0
      0 0 0 0
      pair_query1986.permutations pair_query1828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1828
        1986 1828 84 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1828
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 52 51
        64 1 17 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 37 51
        20 2 27 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 52 43
        20 2 21 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 37 43
        64 1 38 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1527 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1986_1939 :
    rowColumnCheck integerGrams directData pair1986 1939 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1939
    1939 pair_query1939.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1939
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1939
      43 51 41 53 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1986.permutations pair_query1939.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1939
        1986 1939 84 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1939
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 53 51
        68 1 37 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2922 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 41 51
        16 1 36 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2934 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 53 43
        16 1 24 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3458 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 41 43
        68 1 28 27 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3470 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1147 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1986_1958 :
    rowColumnCheck integerGrams directData pair1986 1958 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1958
    1958 pair_query1958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1958
      43 51 42 47 0
      0 0 0 0
      pair_query1986.permutations pair_query1958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1958
        1986 1958 84 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1958
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 47 51
        4 1 37 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 42 51
        80 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2928 ordered_query2865
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 42 47 43
        80 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3459 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 42 43
        4 1 18 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1986_1986 :
    rowColumnCheck integerGrams directData pair1986 1986 = true := by
  apply row_decoded_column integerGrams directData pair1986 pair1986
    1986 pair_query1986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1986
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1986 pair1986
      43 51 43 51 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1986.permutations pair_query1986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1986 pair1986
        1986 1986 84 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1986
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 51 51
        0 0 43 51 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2932 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 43 51
        84 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2932 ordered_query2932
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 43 51 43
        84 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3460 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 43 43
        0 0 51 43 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3460 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1987_0061 :
    rowColumnCheck integerGrams directData pair1987 61 = true := by
  apply row_decoded_column integerGrams directData pair1987 pair0061
    61 pair_query0061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1987 pair0061
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1987 pair0061
      43 52 0 61 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1987.permutations pair_query0061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1987 pair0061
        1987 61 20 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1987 pair_query0061
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 61 52
        65 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2881 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 0 52
        85 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2942 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 61 43
        85 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3484 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 0 43
        65 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3545 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
