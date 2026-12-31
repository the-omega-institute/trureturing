/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch016
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch016.coefficient_0927_0236
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0927_0236 :
    rowColumnCheck integerGrams directData pair0927 236 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0236
    236 pair_query0236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0236
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0236
      15 42 3 41 0
      0 0 0 0
      pair_query0927.permutations pair_query0236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0236
        927 236 133 3 6 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0236
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 41 42
        64 1 13 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 3 42
        197 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 41 15
        197 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 3 15
        64 1 27 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1083 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0927_0298 :
    rowColumnCheck integerGrams directData pair0927 298 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0298
    298 pair_query0298.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0298
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0298
      15 42 4 40 0
      0 0 0 0
      pair_query0927.permutations pair_query0298.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0298
        927 298 133 3 6 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0298
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 40 42
        196 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 4 42
        65 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 40 15
        65 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 4 15
        196 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2854 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0927_0359 :
    rowColumnCheck integerGrams directData pair0927 359 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0359
    359 pair_query0359.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0359
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0359
      15 42 5 39 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0927.permutations pair_query0359.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0359
        927 359 133 3 6 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0359
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 39 42
        204 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1010 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 5 42
        73 3 4 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1044 ordered_query0377
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 5 39 15
        73 3 12 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2819 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 5 15
        204 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2853 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0927_0419 :
    rowColumnCheck integerGrams directData pair0927 419 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0419
    419 pair_query0419.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0419
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0419
      15 42 6 38 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0927.permutations pair_query0419.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0419
        927 419 133 3 6 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0419
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 38 42
        76 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 6 42
        201 3 4 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1043 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 38 15
        201 3 12 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 6 15
        76 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2852 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0927_0478 :
    rowColumnCheck integerGrams directData pair0927 478 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0478
    478 pair_query0478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0478
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0478
      15 42 7 37 0
      0 0 0 0
      pair_query0927.permutations pair_query0478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0478
        927 478 133 3 6 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0478
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 37 42
        68 1 33 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 7 42
        193 3 2 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1042 ordered_query0511
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 7 37 15
        193 3 12 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2821 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 7 15
        68 1 17 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0927_0714 :
    rowColumnCheck integerGrams directData pair0927 714 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0714
    714 pair_query0714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0714
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0714
      15 42 11 43 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0927.permutations pair_query0714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0714
        927 714 133 3 6 5 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0714
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 43 42
        4 1 33 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 11 42
        129 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 43 15
        129 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 11 15
        4 1 27 23 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0927_0927 :
    rowColumnCheck integerGrams directData pair0927 927 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair0927
    927 pair_query0927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0927
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair0927
      15 42 15 42 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0927.permutations pair_query0927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair0927
        927 927 133 3 6 6 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0927
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 42 42
        0 0 15 42 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 15 42
        133 3 6 6 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1047 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 42 15
        133 3 12 12 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 15 15
        0 0 42 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2829 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0927_2136 :
    rowColumnCheck integerGrams directData pair0927 2136 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair2136
    2136 pair_query2136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair2136
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair2136
      15 42 50 61 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0927.permutations pair_query2136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair2136
        927 2136 133 3 6 7 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query2136
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 50 61 42
        81 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1055 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 61 50 42
        212 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1066 ordered_query3392
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 50 61 15
        212 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2864 ordered_query4102
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 50 15
        81 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2875 ordered_query3365
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0927_2151 :
    rowColumnCheck integerGrams directData pair0927 2151 = true := by
  apply row_decoded_column integerGrams directData pair0927 pair2151
    2151 pair_query2151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair2151
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0927 pair2151
      15 42 51 60 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0927.permutations pair_query2151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0927 pair2151
        927 2151 133 3 6 8 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0927 pair_query2151
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 60 42
        213 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1056 ordered_query4062
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 60 51 42
        80 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1065 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 60 15
        80 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2865 ordered_query4035
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 60 51 15
        213 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2874 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0928_0040 :
    rowColumnCheck integerGrams directData pair0928 40 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0040
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0040
      15 43 0 40 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0928.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0040
        928 40 129 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 40 43
        192 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1005 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 0 43
        65 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1045 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 40 15
        65 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2881 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 0 15
        192 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0928_0105 :
    rowColumnCheck integerGrams directData pair0928 105 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0105
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0105
      15 43 1 39 0
      0 0 0 0
      pair_query0928.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0105
        928 105 129 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 39 43
        200 2 19 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 1 43
        73 3 4 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1044 ordered_query0110
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 1 39 15
        73 3 11 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2882 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 1 15
        200 2 14 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0928_0169 :
    rowColumnCheck integerGrams directData pair0928 169 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0169
      15 43 2 38 0
      0 0 0 0
      pair_query0928.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0169
        928 169 129 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 38 43
        72 2 19 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1007 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 2 43
        201 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1043 ordered_query0177
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 2 38 15
        201 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2883 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 2 15
        72 2 14 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2919 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0928_0232 :
    rowColumnCheck integerGrams directData pair0928 232 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0232
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0232
      15 43 3 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0928.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0232
        928 232 129 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 37 43
        64 1 13 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 3 43
        193 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1042 ordered_query0244
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 3 37 15
        193 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2884 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 3 15
        64 1 17 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0683 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0928_0482 :
    rowColumnCheck integerGrams directData pair0928 482 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0482
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0482
      15 43 7 41 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0928.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0482
        928 482 129 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 41 43
        68 1 33 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1012 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 7 43
        197 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1046 ordered_query0512
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 7 41 15
        197 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2888 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 7 15
        68 1 37 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0928_0713 :
    rowColumnCheck integerGrams directData pair0928 713 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0713
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0713
      15 43 11 42 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0928.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0713
        928 713 129 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 42 43
        4 1 33 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1016 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 11 43
        133 3 6 5 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1047 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 42 15
        133 3 13 12 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2892 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 11 15
        4 1 37 23 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0928_0928 :
    rowColumnCheck integerGrams directData pair0928 928 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0928
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair0928
      15 43 15 43 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0928.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair0928
        928 928 129 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 43 43
        0 0 15 43 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 15 43
        129 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 43 15
        129 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2896 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 15 15
        0 0 43 15 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2896 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0928_1127 :
    rowColumnCheck integerGrams directData pair0928 1127 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair1127
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair1127
      15 43 19 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0928.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair1127
        928 1127 129 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 44 43
        66 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1024 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 44 19 43
        195 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1049 ordered_query1316
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 19 44 15
        195 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2900 ordered_query2963
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 19 15
        66 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2925 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0928_1436 :
    rowColumnCheck integerGrams directData pair0928 1436 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair1436
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair1436
      15 43 26 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0928.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair1436
        928 1436 129 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 45 43
        98 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1031 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 45 26 43
        227 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1050 ordered_query1785
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 26 45 15
        227 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2907 ordered_query3030
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 26 15
        98 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2926 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0928_1696 :
    rowColumnCheck integerGrams directData pair0928 1696 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair1696
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair1696
      15 43 33 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0928.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair1696
        928 1696 129 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 46 43
        96 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1038 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 46 33 43
        225 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1051 ordered_query2254
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 33 46 15
        225 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2914 ordered_query3097
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 33 15
        96 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2927 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
