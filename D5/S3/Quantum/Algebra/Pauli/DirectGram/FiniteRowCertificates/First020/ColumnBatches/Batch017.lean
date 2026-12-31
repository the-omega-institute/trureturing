/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch017.coefficient_1175_1758
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1175_1758 :
    rowColumnCheck integerGrams directData pair1175 1758 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1758
    1758 pair_query1758.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1758
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1758
      20 45 35 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1175.permutations pair_query1758.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1758
        1175 1758 37 3 6 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1758
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 43 45
        98 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 35 45
        71 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 43 20
        71 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 35 20
        98 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1175_1788 :
    rowColumnCheck integerGrams directData pair1175 1788 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1788
    1788 pair_query1788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1788
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1788
      20 45 36 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1175.permutations pair_query1788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1788
        1175 1788 37 3 6 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1788
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 42 45
        102 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 36 45
        67 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1382 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 42 20
        67 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3051 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 36 20
        102 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3057 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1175_2157 :
    rowColumnCheck integerGrams directData pair1175 2157 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair2157
    2157 pair_query2157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair2157
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair2157
      20 45 51 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1175.permutations pair_query2157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair2157
        1175 2157 37 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query2157
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 66 45
        19 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 51 45
        54 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 66 20
        54 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 51 20
        19 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1175_2217 :
    rowColumnCheck integerGrams directData pair1175 2217 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair2217
    2217 pair_query2217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair2217
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair2217
      20 45 56 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1175.permutations pair_query2217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair2217
        1175 2217 37 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query2217
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 61 45
        55 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1396 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 56 45
        18 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 61 20
        18 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 56 20
        55 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3076 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1176_0303 :
    rowColumnCheck integerGrams directData pair1176 303 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair0303
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair0303
      20 46 4 45 0
      0 0 0 0
      pair_query1176.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair0303
        1176 303 39 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 45 46
        2 1 14 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 4 46
        37 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1385 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 45 20
        37 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 4 20
        2 1 37 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1484 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1176_1176 :
    rowColumnCheck integerGrams directData pair1176 1176 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1176
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1176
      20 46 20 46 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1176.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1176
        1176 1176 39 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 46 46
        0 0 20 46 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 20 46
        39 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1386 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 46 20
        39 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 20 20
        0 0 46 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3102 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1176_1306 :
    rowColumnCheck integerGrams directData pair1176 1306 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1306
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1306
      20 46 23 41 0
      0 0 0 0
      pair_query1176.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1306
        1176 1306 39 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 41 46
        36 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 23 46
        3 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 41 20
        3 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 23 20
        36 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1176_1468 :
    rowColumnCheck integerGrams directData pair1176 1468 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1468
    1468 pair_query1468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1468
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1468
      20 46 27 37 0
      0 0 0 0
      pair_query1176.permutations pair_query1468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1468
        1176 1468 39 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1468
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 37 46
        32 1 34 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 27 46
        7 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 37 20
        7 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 27 20
        32 1 17 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1176_1513 :
    rowColumnCheck integerGrams directData pair1176 1513 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1513
    1513 pair_query1513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1513
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1513
      20 46 28 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1176.permutations pair_query1513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1513
        1176 1513 39 3 5 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1513
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 43 46
        96 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 28 46
        71 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1383 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 43 20
        71 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3110 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 28 20
        96 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3125 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1176_1550 :
    rowColumnCheck integerGrams directData pair1176 1550 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1550
    1550 pair_query1550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1550
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1550
      20 46 29 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1176.permutations pair_query1550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1550
        1176 1550 39 3 5 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1550
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 42 46
        100 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 29 46
        67 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 42 20
        67 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 29 20
        100 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1176_1727 :
    rowColumnCheck integerGrams directData pair1176 1727 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1727
    1727 pair_query1727.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1727
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1727
      20 46 34 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1176.permutations pair_query1727.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1727
        1176 1727 39 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1727
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 44 46
        34 1 24 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 34 46
        5 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 44 20
        5 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 34 20
        34 1 37 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1176_2156 :
    rowColumnCheck integerGrams directData pair1176 2156 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair2156
    2156 pair_query2156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair2156
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair2156
      20 46 51 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1176.permutations pair_query2156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair2156
        1176 2156 39 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query2156
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 65 46
        19 2 5 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 51 46
        52 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1405 ordered_query3463
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 51 65 20
        52 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3133 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 51 20
        19 2 23 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1176_2206 :
    rowColumnCheck integerGrams directData pair1176 2206 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair2206
    2206 pair_query2206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair2206
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair2206
      20 46 55 61 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1176.permutations pair_query2206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair2206
        1176 2206 39 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query2206
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 61 46
        53 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query4133
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 55 46
        18 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 61 20
        18 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 61 55 20
        53 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3143 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1177_0312 :
    rowColumnCheck integerGrams directData pair1177 312 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair0312
    312 pair_query0312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair0312
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair0312
      20 47 4 54 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1177.permutations pair_query0312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair0312
        1177 312 23 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query0312
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 54 47
        2 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 4 47
        21 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 54 20
        21 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 4 20
        2 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1177_0987 :
    rowColumnCheck integerGrams directData pair1177 987 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair0987
    987 pair_query0987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair0987
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair0987
      20 47 16 51 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1177.permutations pair_query0987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair0987
        1177 987 23 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query0987
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 51 47
        4 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1356 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 16 47
        19 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 51 20
        19 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 16 20
        4 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1177_1177 :
    rowColumnCheck integerGrams directData pair1177 1177 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1177
    1177 pair_query1177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1177
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1177
      20 47 20 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1177.permutations pair_query1177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1177
        1177 1177 23 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1177
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 47 47
        0 0 20 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 20 47
        23 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 47 20
        23 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 20 20
        0 0 47 20 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3169 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1177_1229 :
    rowColumnCheck integerGrams directData pair1177 1229 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1229
    1229 pair_query1229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1229
      20 47 21 53 0
      0 0 0 0
      pair_query1177.permutations pair_query1229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1229
        1177 1229 23 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1229
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 53 47
        64 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 21 47
        87 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 53 20
        87 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 21 20
        64 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1177_1273 :
    rowColumnCheck integerGrams directData pair1177 1273 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1273
    1273 pair_query1273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1273
      20 47 22 52 0
      0 0 0 0
      pair_query1177.permutations pair_query1273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1273
        1177 1273 23 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1273
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 52 47
        68 1 24 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 22 47
        83 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 52 20
        83 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 22 20
        68 1 8 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0354 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1177_1487 :
    rowColumnCheck integerGrams directData pair1177 1487 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1487
    1487 pair_query1487.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1487
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1487
      20 47 27 56 0
      0 0 0 0
      pair_query1177.permutations pair_query1487.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1487
        1177 1487 23 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1487
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 56 47
        32 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 27 47
        55 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 56 20
        55 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 27 20
        32 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
