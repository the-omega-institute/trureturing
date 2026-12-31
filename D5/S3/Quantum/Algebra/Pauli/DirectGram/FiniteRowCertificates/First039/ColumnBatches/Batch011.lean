/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch011.coefficient_1885_0193
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Entries039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1885_0193 :
    rowColumnCheck integerGrams directData pair1885 193 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0193
    193 pair_query0193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0193
      39 52 2 62 0
      0 0 0 0
      pair_query1885.permutations pair_query0193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0193
        1885 193 220 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0193
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 62 52
        1 1 12 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 2 52
        221 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 62 39
        221 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3486 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 2 39
        1 1 25 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1002 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1885_0444 :
    rowColumnCheck integerGrams directData pair1885 444 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0444
    444 pair_query0444.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0444
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0444
      39 52 6 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1885.permutations pair_query0444.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0444
        1885 444 220 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0444
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 63 52
        5 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2619 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 6 52
        217 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2676 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 63 39
        217 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3490 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 6 39
        5 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1885_0559 :
    rowColumnCheck integerGrams directData pair1885 559 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0559
    559 pair_query0559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0559
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0559
      39 52 8 59 0
      0 0 0 0
      pair_query1885.permutations pair_query0559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0559
        1885 559 220 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0559
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 59 52
        205 3 8 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query4005
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 8 52
        17 1 22 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 59 39
        17 1 15 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 59 8 39
        205 3 15 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3543 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1885_0618 :
    rowColumnCheck integerGrams directData pair1885 618 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0618
    618 pair_query0618.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0618
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0618
      39 52 9 60 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1885.permutations pair_query0618.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0618
        1885 618 220 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0618
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 60 52
        197 3 9 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2622 ordered_query4072
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 9 52
        25 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2673 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 60 39
        25 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3493 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 60 9 39
        197 3 15 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3544 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1885_0672 :
    rowColumnCheck integerGrams directData pair1885 672 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0672
    672 pair_query0672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0672
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0672
      39 52 10 57 0
      0 0 0 0
      pair_query1885.permutations pair_query0672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0672
        1885 672 220 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0672
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 57 52
        69 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 10 52
        153 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 57 39
        153 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3494 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 10 39
        69 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1885_0729 :
    rowColumnCheck integerGrams directData pair1885 729 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0729
    729 pair_query0729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0729
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0729
      39 52 11 58 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1885.permutations pair_query0729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0729
        1885 729 220 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0729
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 58 52
        77 3 9 16 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2624 ordered_query3938
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 11 52
        145 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2671 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 58 39
        145 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3495 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 58 11 39
        77 3 15 4 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3542 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1885_0894 :
    rowColumnCheck integerGrams directData pair1885 894 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair0894
    894 pair_query0894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair0894
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair0894
      39 52 14 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1885.permutations pair_query0894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair0894
        1885 894 220 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query0894
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 61 52
        65 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 14 52
        157 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 61 39
        157 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 14 39
        65 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1885_1885 :
    rowColumnCheck integerGrams directData pair1885 1885 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair1885
    1885 pair_query1885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair1885
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair1885
      39 52 39 52 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1885.permutations pair_query1885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair1885
        1885 1885 220 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query1885
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 52 52
        0 0 39 52 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 39 52
        220 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2665 ordered_query2665
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 39 52 39
        220 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3523 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 39 39
        0 0 52 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3523 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1885_1960 :
    rowColumnCheck integerGrams directData pair1885 1960 = true := by
  apply row_decoded_column integerGrams directData pair1885 pair1960
    1960 pair_query1960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1885 pair1960
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1885 pair1960
      39 52 42 49 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1885.permutations pair_query1960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1885 pair1960
        1885 1960 220 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1885 pair_query1960
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 49 52
        204 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 42 52
        16 1 32 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 49 39
        16 1 25 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 42 39
        204 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1886_0194 :
    rowColumnCheck integerGrams directData pair1886 194 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0194
    194 pair_query0194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0194
      39 53 2 63 0
      0 0 0 0
      pair_query1886.permutations pair_query0194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0194
        1886 194 216 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0194
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 63 53
        1 1 12 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 2 53
        217 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 63 39
        217 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3553 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 2 39
        1 1 26 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1042 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1886_0443 :
    rowColumnCheck integerGrams directData pair1886 443 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0443
    443 pair_query0443.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0443
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0443
      39 53 6 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1886.permutations pair_query0443.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0443
        1886 443 216 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0443
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 62 53
        5 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 6 53
        221 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 62 39
        221 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3557 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 6 39
        5 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1886_0676 :
    rowColumnCheck integerGrams directData pair1886 676 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0676
    676 pair_query0676.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0676
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0676
      39 53 10 61 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1886.permutations pair_query0676.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0676
        1886 676 216 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0676
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 61 53
        69 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2623 ordered_query4140
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 10 53
        157 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2674 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 61 39
        157 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3561 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 61 10 39
        69 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3612 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1886_0785 :
    rowColumnCheck integerGrams directData pair1886 785 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0785
    785 pair_query0785.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0785
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0785
      39 53 12 59 0
      0 0 0 0
      pair_query1886.permutations pair_query0785.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0785
        1886 785 216 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0785
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 59 53
        201 3 8 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query4006
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 12 53
        17 1 22 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 59 39
        17 1 16 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 59 12 39
        201 3 15 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3610 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1886_0840 :
    rowColumnCheck integerGrams directData pair1886 840 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0840
    840 pair_query0840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0840
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0840
      39 53 13 60 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1886.permutations pair_query0840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0840
        1886 840 216 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0840
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 60 53
        193 3 9 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2626 ordered_query4073
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 13 53
        25 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2673 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 60 39
        25 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3564 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 60 13 39
        193 3 15 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3611 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1886_0890 :
    rowColumnCheck integerGrams directData pair1886 890 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0890
    890 pair_query0890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0890
      39 53 14 57 0
      0 0 0 0
      pair_query1886.permutations pair_query0890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0890
        1886 890 216 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0890
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 57 53
        65 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query3872
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 14 53
        153 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 57 39
        153 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 57 14 39
        65 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3608 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1886_0943 :
    rowColumnCheck integerGrams directData pair1886 943 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair0943
    943 pair_query0943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair0943
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair0943
      39 53 15 58 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1886.permutations pair_query0943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair0943
        1886 943 216 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query0943
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 58 53
        73 3 9 16 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2628 ordered_query3939
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 15 53
        145 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2671 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 58 39
        145 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3566 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 58 15 39
        73 3 15 4 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3609 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1886_1886 :
    rowColumnCheck integerGrams directData pair1886 1886 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair1886
    1886 pair_query1886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair1886
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair1886
      39 53 39 53 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1886.permutations pair_query1886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair1886
        1886 1886 216 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query1886
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 53 53
        0 0 39 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 39 53
        216 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 53 39
        216 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3590 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 39 39
        0 0 53 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3590 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1886_1984 :
    rowColumnCheck integerGrams directData pair1886 1984 = true := by
  apply row_decoded_column integerGrams directData pair1886 pair1984
    1984 pair_query1984.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1886 pair1984
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1886 pair1984
      39 53 43 49 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1886.permutations pair_query1984.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1886 pair1984
        1886 1984 216 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1886 pair_query1984
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 49 53
        200 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 43 53
        16 1 32 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 49 39
        16 1 26 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 43 39
        200 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1887_0195 :
    rowColumnCheck integerGrams directData pair1887 195 = true := by
  apply row_decoded_column integerGrams directData pair1887 pair0195
    195 pair_query0195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1887 pair0195
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1887 pair0195
      39 54 2 64 0
      0 0 0 0
      pair_query1887.permutations pair_query0195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1887 pair0195
        1887 195 154 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1887 pair_query0195
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 64 54
        1 1 12 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 64 2 54
        155 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2677 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 64 39
        155 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query4327
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 2 39
        1 1 27 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1082 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
