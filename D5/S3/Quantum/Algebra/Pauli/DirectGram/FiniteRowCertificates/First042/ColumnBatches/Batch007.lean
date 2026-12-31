/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch007.coefficient_1961_0673
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Entries042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1961_0673 :
    rowColumnCheck integerGrams directData pair1961 673 = true := by
  apply row_decoded_column integerGrams directData pair1961 pair0673
    673 pair_query0673.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1961 pair0673
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1961 pair0673
      42 50 10 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1961.permutations pair_query0673.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1961 pair0673
        1961 673 212 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1961 pair_query0673
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 58 50
        137 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2824 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 58 10 50
        93 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2872 ordered_query0720
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 10 58 42
        93 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3360 ordered_query3928
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 10 42
        137 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1961_0728 :
    rowColumnCheck integerGrams directData pair1961 728 = true := by
  apply row_decoded_column integerGrams directData pair1961 pair0728
    728 pair_query0728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1961 pair0728
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1961 pair0728
      42 50 11 57 0
      0 0 0 0
      pair_query1961.permutations pair_query0728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1961 pair0728
        1961 728 212 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1961 pair_query0728
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 57 50
        129 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 11 50
        85 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 57 42
        85 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3361 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 11 42
        129 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1961_0946 :
    rowColumnCheck integerGrams directData pair1961 946 = true := by
  apply row_decoded_column integerGrams directData pair1961 pair0946
    946 pair_query0946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1961 pair0946
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1961 pair0946
      42 50 15 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1961.permutations pair_query0946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1961 pair0946
        1961 946 212 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1961 pair_query0946
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 61 50
        133 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2829 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 15 50
        81 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2875 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 61 42
        81 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3365 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 15 42
        133 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3411 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1961_1912 :
    rowColumnCheck integerGrams directData pair1961 1912 = true := by
  apply row_decoded_column integerGrams directData pair1961 pair1912
    1912 pair_query1912.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1961 pair1912
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1961 pair1912
      42 50 40 52 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1961.permutations pair_query1912.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1961 pair1912
        1961 1912 212 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1961 pair_query1912
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 52 50
        196 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2854 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 40 50
        16 1 35 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 52 42
        16 1 23 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 40 42
        196 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3402 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1961_1961 :
    rowColumnCheck integerGrams directData pair1961 1961 = true := by
  apply row_decoded_column integerGrams directData pair1961 pair1961
    1961 pair_query1961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1961 pair1961
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1961 pair1961
      42 50 42 50 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1961.permutations pair_query1961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1961 pair1961
        1961 1961 212 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1961 pair_query1961
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 50 50
        0 0 42 50 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 50 42 50
        212 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2864 ordered_query2864
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 42 50 42
        212 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3392 ordered_query3392
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 42 42
        0 0 50 42 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3392 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1962_0063 :
    rowColumnCheck integerGrams directData pair1962 63 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0063
    63 pair_query0063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0063
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0063
      42 51 0 63 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1962.permutations pair_query0063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0063
        1962 63 80 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0063
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 63 51
        69 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query4272
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 0 51
        21 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2877 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 63 42
        21 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 63 0 42
        69 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3480 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_1962_0320 :
    rowColumnCheck integerGrams directData pair1962 320 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0320
    320 pair_query0320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0320
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0320
      42 51 4 62 0
      0 0 0 0
      pair_query1962.permutations pair_query0320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0320
        1962 320 80 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0320
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 62 51
        65 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 4 51
        17 1 25 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 62 42
        17 1 14 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 4 42
        65 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3479 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1962_0561 :
    rowColumnCheck integerGrams directData pair1962 561 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0561
    561 pair_query0561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0561
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0561
      42 51 8 61 0
      0 0 0 0
      pair_query1962.permutations pair_query0561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0561
        1962 561 80 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0561
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 61 51
        1 1 15 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 8 51
        81 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2875 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 61 42
        81 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3425 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 8 42
        1 1 24 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1962_0783 :
    rowColumnCheck integerGrams directData pair1962 783 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0783
    783 pair_query0783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0783
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0783
      42 51 12 57 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1962.permutations pair_query0783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0783
        1962 783 80 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0783
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 57 51
        5 2 18 24 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 12 51
        85 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 57 42
        85 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 12 42
        5 2 21 9 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1962_0838 :
    rowColumnCheck integerGrams directData pair1962 838 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0838
    838 pair_query0838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0838
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0838
      42 51 13 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1962.permutations pair_query0838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0838
        1962 838 80 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0838
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 58 51
        13 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2827 ordered_query3937
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 58 13 51
        93 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2872 ordered_query0922
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 13 58 42
        93 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3430 ordered_query3928
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 58 13 42
        13 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3475 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1962_0892 :
    rowColumnCheck integerGrams directData pair1962 892 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0892
    892 pair_query0892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0892
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0892
      42 51 14 59 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1962.permutations pair_query0892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0892
        1962 892 80 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0892
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 59 51
        141 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query4004
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 59 14 51
        221 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2873 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 59 42
        221 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3431 ordered_query3995
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 59 14 42
        141 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3476 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1962_0945 :
    rowColumnCheck integerGrams directData pair1962 945 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair0945
    945 pair_query0945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair0945
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair0945
      42 51 15 60 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1962.permutations pair_query0945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair0945
        1962 945 80 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query0945
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 60 51
        133 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query4071
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 60 15 51
        213 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2874 ordered_query1056
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 15 60 42
        213 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3432 ordered_query4062
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 60 15 42
        133 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3477 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1962_1285 :
    rowColumnCheck integerGrams directData pair1962 1285 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1285
    1285 pair_query1285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1285
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1285
      42 51 22 64 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1962.permutations pair_query1285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1285
        1962 1285 80 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1285
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 64 51
        7 3 9 17 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2836 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 64 22 51
        87 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2878 ordered_query1525
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 22 64 42
        87 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3439 ordered_query4330
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 22 42
        7 3 14 4 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3481 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1962_1573 :
    rowColumnCheck integerGrams directData pair1962 1573 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1573
    1573 pair_query1573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1573
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1573
      42 51 29 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1962.permutations pair_query1573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1573
        1962 1573 80 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1573
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 29 65 51
        39 3 9 17 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2843 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 65 29 51
        119 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2879 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 65 42
        119 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query4397
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 29 42
        39 3 14 4 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3482 ordered_query1985
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1962_1812 :
    rowColumnCheck integerGrams directData pair1962 1812 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1812
    1812 pair_query1812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1812
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1812
      42 51 36 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1962.permutations pair_query1812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1812
        1962 1812 80 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1812
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 66 51
        37 3 9 17 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2850 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 66 36 51
        117 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2880 ordered_query2463
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 36 66 42
        117 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3453 ordered_query4464
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 36 42
        37 3 14 4 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3483 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1962_1829 :
    rowColumnCheck integerGrams directData pair1962 1829 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1829
    1829 pair_query1829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1829
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1829
      42 51 37 53 0
      0 0 0 0
      pair_query1962.permutations pair_query1829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1829
        1962 1829 80 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1829
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 53 51
        68 1 17 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 37 51
        20 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2867 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 53 42
        20 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 37 42
        68 1 28 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1127 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1962_1938 :
    rowColumnCheck integerGrams directData pair1962 1938 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1938
    1938 pair_query1938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1938
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1938
      42 51 41 52 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1962.permutations pair_query1938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1938
        1962 1938 80 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1938
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 52 51
        64 1 27 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2855 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 41 51
        16 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2866 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 52 42
        16 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3458 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 41 42
        64 1 38 37 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3469 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1557 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1962_1962 :
    rowColumnCheck integerGrams directData pair1962 1962 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1962
    1962 pair_query1962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1962
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1962
      42 51 42 51 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1962.permutations pair_query1962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1962
        1962 1962 80 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1962
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 51 51
        0 0 42 51 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2865 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 42 51
        80 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2865 ordered_query2865
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 42 51 42
        80 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3459 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 42 42
        0 0 51 42 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3459 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1962_1982 :
    rowColumnCheck integerGrams directData pair1962 1982 = true := by
  apply row_decoded_column integerGrams directData pair1962 pair1982
    1982 pair_query1982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1962 pair1982
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1962 pair1982
      42 51 43 47 0
      0 0 0 0
      pair_query1962.permutations pair_query1982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1962 pair1982
        1962 1982 80 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1962 pair_query1982
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 47 51
        4 1 27 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 43 51
        84 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2861 ordered_query2932
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 43 47 42
        84 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3460 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 43 42
        4 1 18 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0757 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
