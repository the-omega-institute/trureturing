/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch013.coefficient_1119_0224
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1119_0224 :
    rowColumnCheck integerGrams directData pair1119 224 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0224
    224 pair_query0224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0224
      19 36 3 29 0
      0 0 0 0
      pair_query1119.permutations pair_query0224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0224
        1119 224 226 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0224
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 29 36
        2 1 13 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 29 3 36
        224 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1302 ordered_query0237
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 3 29 19
        224 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2415 ordered_query1962
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 3 19
        2 1 36 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1443 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1119_0469 :
    rowColumnCheck integerGrams directData pair1119 469 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0469
    469 pair_query0469.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0469
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0469
      19 36 7 28 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1119.permutations pair_query0469.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0469
        1119 469 226 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0469
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 28 36
        6 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 28 7 36
        228 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1301 ordered_query0505
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 7 28 19
        228 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2419 ordered_query1895
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 7 19
        6 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2440 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1119_0698 :
    rowColumnCheck integerGrams directData pair1119 698 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0698
    698 pair_query0698.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0698
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0698
      19 36 11 27 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1119.permutations pair_query0698.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0698
        1119 698 226 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0698
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 27 36
        70 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 11 36
        164 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1300 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 27 19
        164 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2423 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 11 19
        70 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2439 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1119_0752 :
    rowColumnCheck integerGrams directData pair1119 752 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0752
    752 pair_query0752.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0752
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0752
      19 36 12 26 0
      0 0 0 0
      pair_query1119.permutations pair_query0752.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0752
        1119 752 226 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0752
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 12 26 36
        194 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1285 ordered_query1778
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 12 36
        32 1 33 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 26 19
        32 1 16 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 26 12 19
        194 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2438 ordered_query0823
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1119_0805 :
    rowColumnCheck integerGrams directData pair1119 805 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0805
    805 pair_query0805.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0805
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0805
      19 36 13 25 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1119.permutations pair_query0805.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0805
        1119 805 226 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0805
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 25 36
        202 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1286 ordered_query1711
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 13 36
        40 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 25 19
        40 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2425 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 25 13 19
        202 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2437 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1119_0857 :
    rowColumnCheck integerGrams directData pair1119 857 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0857
    857 pair_query0857.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0857
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0857
      19 36 14 24 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1119.permutations pair_query0857.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0857
        1119 857 226 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0857
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 14 24 36
        74 3 10 14 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1287 ordered_query1644
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 14 36
        168 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 24 19
        168 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2426 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 24 14 19
        74 3 17 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2436 ordered_query0957
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1119_0908 :
    rowColumnCheck integerGrams directData pair1119 908 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair0908
    908 pair_query0908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair0908
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair0908
      19 36 15 23 0
      0 0 0 0
      pair_query1119.permutations pair_query0908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair0908
        1119 908 226 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query0908
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 23 36
        66 2 13 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 15 36
        160 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 23 19
        160 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2427 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 15 19
        66 2 25 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2435 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1119_1119 :
    rowColumnCheck integerGrams directData pair1119 1119 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair1119
    1119 pair_query1119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair1119
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair1119
      19 36 19 36 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1119.permutations pair_query1119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair1119
        1119 1119 226 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query1119
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 36 36
        0 0 19 36 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 36 19 36
        226 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1309 ordered_query1309
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 19 36 19
        226 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2431 ordered_query2431
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 19 19
        0 0 36 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2431 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1119_1254 :
    rowColumnCheck integerGrams directData pair1119 1254 = true := by
  apply row_decoded_column integerGrams directData pair1119 pair1254
    1254 pair_query1254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1119 pair1254
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1119 pair1254
      19 36 22 33 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1119.permutations pair_query1254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1119 pair1254
        1119 1254 226 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1119 pair_query1254
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 33 36
        192 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 22 36
        34 1 23 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 33 19
        34 1 36 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 22 19
        192 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1120_0239 :
    rowColumnCheck integerGrams directData pair1120 239 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair0239
    239 pair_query0239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair0239
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair0239
      19 37 3 44 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1120.permutations pair_query0239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair0239
        1120 239 131 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query0239
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 44 37
        2 1 13 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 3 37
        129 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 44 19
        129 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 3 19
        2 1 7 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0283 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1120_0976 :
    rowColumnCheck integerGrams directData pair1120 976 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair0976
    976 pair_query0976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair0976
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair0976
      19 37 16 40 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1120.permutations pair_query0976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair0976
        1120 976 131 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query0976
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 40 37
        128 1 14 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1289 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 16 37
        3 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 40 19
        3 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 16 19
        128 1 7 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0284 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1120_1025 :
    rowColumnCheck integerGrams directData pair1120 1025 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair1025
    1025 pair_query1025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair1025
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair1025
      19 37 17 39 0
      0 0 0 0
      pair_query1120.permutations pair_query1025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair1025
        1120 1025 131 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query1025
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 39 37
        136 1 34 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 17 37
        11 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 39 19
        11 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 17 19
        136 1 7 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0304 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1120_1073 :
    rowColumnCheck integerGrams directData pair1120 1073 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair1073
    1073 pair_query1073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair1073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair1073
      19 37 18 38 0
      0 0 0 0
      pair_query1120.permutations pair_query1073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair1073
        1120 1073 131 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query1073
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 38 37
        8 1 34 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 18 37
        139 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 38 19
        139 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 18 19
        8 1 7 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0304 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1120_1120 :
    rowColumnCheck integerGrams directData pair1120 1120 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair1120
    1120 pair_query1120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair1120
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair1120
      19 37 19 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1120.permutations pair_query1120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair1120
        1120 1120 131 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query1120
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 37 37
        0 0 19 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 19 37
        131 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 37 19
        131 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 19 19
        0 0 37 19 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2498 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1120_1437 :
    rowColumnCheck integerGrams directData pair1120 1437 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair1437
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair1437
      19 37 26 46 0
      0 0 0 0
      pair_query1120.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair1437
        1120 1437 131 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 46 37
        32 1 33 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 26 37
        163 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1319 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 46 19
        163 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 26 19
        32 1 7 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0303 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1120_1695 :
    rowColumnCheck integerGrams directData pair1120 1695 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair1695
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair1695
      19 37 33 45 0
      0 0 0 0
      pair_query1120.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair1695
        1120 1695 131 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 45 37
        34 1 23 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0937 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 33 37
        161 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 45 19
        161 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 33 19
        34 1 7 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1120_2139 :
    rowColumnCheck integerGrams directData pair1120 2139 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair2139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair2139
      19 37 50 64 0
      0 0 0 0
      pair_query1120.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair2139
        1120 2139 131 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 64 37
        19 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 50 37
        144 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 64 19
        144 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 50 19
        19 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1120_2193 :
    rowColumnCheck integerGrams directData pair1120 2193 = true := by
  apply row_decoded_column integerGrams directData pair1120 pair2193
    2193 pair_query2193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1120 pair2193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1120 pair2193
      19 37 54 60 0
      0 0 0 0
      pair_query1120.permutations pair_query2193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1120 pair2193
        1120 2193 131 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1120 pair_query2193
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 60 37
        145 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 54 37
        18 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 60 19
        18 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 54 19
        145 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1121_0175 :
    rowColumnCheck integerGrams directData pair1121 175 = true := by
  apply row_decoded_column integerGrams directData pair1121 pair0175
    175 pair_query0175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1121 pair0175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1121 pair0175
      19 38 2 44 0
      0 0 0 0
      pair_query1121.permutations pair_query0175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1121 pair0175
        1121 175 139 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1121 pair_query0175
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 44 38
        10 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 2 38
        129 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 44 19
        129 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 2 19
        10 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
