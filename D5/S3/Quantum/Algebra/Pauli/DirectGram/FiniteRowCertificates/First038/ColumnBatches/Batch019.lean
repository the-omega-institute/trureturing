/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch019
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch019.coefficient_1869_0120
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1869_0120 :
    rowColumnCheck integerGrams directData pair1869 120 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair0120
    120 pair_query0120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair0120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair0120
      38 64 1 54 0
      0 0 0 0
      pair_query1869.permutations pair_query0120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair0120
        1869 120 27 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query0120
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 54 64
        1 1 11 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 54 1 64
        26 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2600 ordered_query0131
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 1 54 38
        26 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4289 ordered_query3656
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 1 38
        1 1 37 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1481 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1869_0984 :
    rowColumnCheck integerGrams directData pair1869 984 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair0984
    984 pair_query0984.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair0984
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair0984
      38 64 16 48 0
      0 0 0 0
      pair_query1869.permutations pair_query0984.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair0984
        1869 984 27 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query0984
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 48 64
        11 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2562 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 16 64
        16 1 31 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 48 38
        16 1 17 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 16 38
        11 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4336 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1869_1033 :
    rowColumnCheck integerGrams directData pair1869 1033 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair1033
    1033 pair_query1033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair1033
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair1033
      38 64 17 47 0
      0 0 0 0
      pair_query1869.permutations pair_query1033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair1033
        1869 1033 27 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query1033
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 47 64
        3 2 11 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2563 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 17 64
        24 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2593 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 47 38
        24 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 17 38
        3 2 25 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1869_1085 :
    rowColumnCheck integerGrams directData pair1869 1085 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair1085
    1085 pair_query1085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair1085
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair1085
      38 64 18 50 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1869.permutations pair_query1085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair1085
        1869 1085 27 3 7 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query1085
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 18 50 64
        131 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2564 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 18 64
        152 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 50 38
        152 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 18 38
        131 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query1244
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1869_1132 :
    rowColumnCheck integerGrams directData pair1869 1132 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair1132
    1132 pair_query1132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair1132
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair1132
      38 64 19 49 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1869.permutations pair_query1132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair1132
        1869 1132 27 3 7 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query1132
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 49 64
        139 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2565 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 19 64
        144 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 49 38
        144 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4307 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 19 38
        139 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4337 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1869_1364 :
    rowColumnCheck integerGrams directData pair1869 1364 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair1364
    1364 pair_query1364.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair1364
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair1364
      38 64 24 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1869.permutations pair_query1364.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair1364
        1869 1364 27 3 7 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query1364
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 56 64
        35 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2570 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 56 24 64
        56 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2602 ordered_query1672
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 24 56 38
        56 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4312 ordered_query3790
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 24 38
        35 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1869_1636 :
    rowColumnCheck integerGrams directData pair1869 1636 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair1636
    1636 pair_query1636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair1636
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair1636
      38 64 31 55 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1869.permutations pair_query1636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair1636
        1869 1636 27 3 7 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query1636
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 55 64
        33 2 11 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2577 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 55 31 64
        58 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2601 ordered_query2141
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 31 55 38
        58 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4319 ordered_query3723
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 31 38
        33 2 27 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1869_1869 :
    rowColumnCheck integerGrams directData pair1869 1869 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair1869
    1869 pair_query1869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair1869
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair1869
      38 64 38 64 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1869.permutations pair_query1869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair1869
        1869 1869 27 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query1869
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 64 64
        0 0 38 64 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 64 38 64
        27 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2610 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 64 38
        27 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4326 ordered_query4326
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 38 38
        0 0 64 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4326 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1869_2016 :
    rowColumnCheck integerGrams directData pair1869 2016 = true := by
  apply row_decoded_column integerGrams directData pair1869 pair2016
    2016 pair_query2016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1869 pair2016
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1869 pair2016
      38 64 44 58 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1869.permutations pair_query2016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1869 pair2016
        1869 2016 27 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1869 pair_query2016
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 58 64
        10 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 44 64
        17 1 21 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0867 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 58 38
        17 1 37 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 44 38
        10 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1870_0121 :
    rowColumnCheck integerGrams directData pair1870 121 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair0121
    121 pair_query0121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair0121
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair0121
      38 65 1 55 0
      0 0 0 0
      pair_query1870.permutations pair_query0121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair0121
        1870 121 59 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query0121
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 55 65
        1 1 11 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 55 1 65
        58 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2601 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 55 38
        58 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query3723
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 1 38
        1 1 38 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1521 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1870_1042 :
    rowColumnCheck integerGrams directData pair1870 1042 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1042
    1042 pair_query1042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1042
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1042
      38 65 17 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1870.permutations pair_query1042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1042
        1870 1042 59 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1042
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 56 65
        3 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2563 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 56 17 65
        56 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2602 ordered_query1204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 17 56 38
        56 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4372 ordered_query3790
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 17 38
        3 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1870_1313 :
    rowColumnCheck integerGrams directData pair1870 1313 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1313
    1313 pair_query1313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1313
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1313
      38 65 23 48 0
      0 0 0 0
      pair_query1870.permutations pair_query1313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1313
        1870 1313 59 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1313
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 48 65
        43 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2569 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 23 65
        16 1 31 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 48 38
        16 1 18 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 23 38
        43 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1870_1355 :
    rowColumnCheck integerGrams directData pair1870 1355 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1355
    1355 pair_query1355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1355
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1355
      38 65 24 47 0
      0 0 0 0
      pair_query1870.permutations pair_query1355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1355
        1870 1355 59 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1355
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 47 65
        35 2 11 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2570 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 24 65
        24 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2593 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 47 38
        24 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 24 38
        35 2 25 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1870_1400 :
    rowColumnCheck integerGrams directData pair1870 1400 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1400
    1400 pair_query1400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1400
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1400
      38 65 25 50 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1870.permutations pair_query1400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1400
        1870 1400 59 3 7 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1400
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 50 65
        163 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2571 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 25 65
        152 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 50 38
        152 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 25 38
        163 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1870_1440 :
    rowColumnCheck integerGrams directData pair1870 1440 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1440
    1440 pair_query1440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1440
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1440
      38 65 26 49 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1870.permutations pair_query1440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1440
        1870 1440 59 3 7 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1440
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 49 65
        171 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2572 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 26 65
        144 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 49 38
        144 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 26 38
        171 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4404 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1870_1635 :
    rowColumnCheck integerGrams directData pair1870 1635 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1635
    1635 pair_query1635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1635
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1635
      38 65 31 54 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1870.permutations pair_query1635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1635
        1870 1635 59 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1635
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 54 65
        33 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2577 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 54 31 65
        26 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2600 ordered_query2142
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 31 54 38
        26 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4386 ordered_query3656
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 31 38
        33 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4409 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1870_1870 :
    rowColumnCheck integerGrams directData pair1870 1870 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair1870
    1870 pair_query1870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair1870
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair1870
      38 65 38 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1870.permutations pair_query1870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair1870
        1870 1870 59 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query1870
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 65 65
        0 0 38 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 65 38 65
        59 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2611 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 65 38
        59 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4393 ordered_query4393
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 38 38
        0 0 65 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4393 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1870_2038 :
    rowColumnCheck integerGrams directData pair1870 2038 = true := by
  apply row_decoded_column integerGrams directData pair1870 pair2038
    2038 pair_query2038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1870 pair2038
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1870 pair2038
      38 65 45 58 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1870.permutations pair_query2038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1870 pair2038
        1870 2038 59 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1870 pair_query2038
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 58 65
        42 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2591 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 45 65
        17 1 21 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0868 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 58 38
        17 1 38 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 45 38
        42 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1871_0122 :
    rowColumnCheck integerGrams directData pair1871 122 = true := by
  apply row_decoded_column integerGrams directData pair1871 pair0122
    122 pair_query0122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1871 pair0122
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1871 pair0122
      38 66 1 56 0
      0 0 0 0
      pair_query1871.permutations pair_query0122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1871 pair0122
        1871 122 57 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1871 pair_query0122
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 56 66
        1 1 11 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 56 1 66
        56 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2602 ordered_query0133
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 1 56 38
        56 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4423 ordered_query3790
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 1 38
        1 1 39 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1561 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
