/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch026
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch026.coefficient_0542_2168
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0542_2168 :
    rowColumnCheck integerGrams directData pair0542 2168 = true := by
  apply row_decoded_column integerGrams directData pair0542 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0542 pair2168
      8 42 52 62 0
      0 0 0 0
      pair_query0542.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0542 pair2168
        542 2168 1 1 5 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 62 42
        17 1 5 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 52 42
        16 1 5 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 62 8
        16 1 35 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 52 8
        17 1 25 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0542_2183 :
    rowColumnCheck integerGrams directData pair0542 2183 = true := by
  apply row_decoded_column integerGrams directData pair0542 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0542 pair2183
      8 42 53 63 0
      0 0 0 0
      pair_query0542.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0542 pair2183
        542 2183 1 1 5 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 63 42
        21 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 53 42
        20 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 63 8
        20 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2867 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 53 8
        21 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0542_2197 :
    rowColumnCheck integerGrams directData pair0542 2197 = true := by
  apply row_decoded_column integerGrams directData pair0542 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2197
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0542 pair2197
      8 42 54 64 0
      0 0 0 0
      pair_query0542.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0542 pair2197
        542 2197 1 1 5 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 64 42
        87 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query4330
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 54 42
        86 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query3660
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 54 64 8
        86 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2868 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 64 54 8
        87 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2878 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0542_2210 :
    rowColumnCheck integerGrams directData pair0542 2210 = true := by
  apply row_decoded_column integerGrams directData pair0542 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0542 pair2210
      8 42 55 65 0
      0 0 0 0
      pair_query0542.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0542 pair2210
        542 2210 1 1 5 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 65 42
        119 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query4397
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 55 42
        118 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query3727
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 55 65 8
        118 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2869 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 65 55 8
        119 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2879 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0542_2222 :
    rowColumnCheck integerGrams directData pair0542 2222 = true := by
  apply row_decoded_column integerGrams directData pair0542 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0542 pair2222
      8 42 56 66 0
      0 0 0 0
      pair_query0542.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0542 pair2222
        542 2222 1 1 5 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 66 42
        117 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query4464
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 56 42
        116 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 66 8
        116 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 66 56 8
        117 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2880 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_0041 :
    rowColumnCheck integerGrams directData pair0543 41 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0041
    41 pair_query0041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0041
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0041
      8 43 0 41 0
      0 0 0 0
      pair_query0543.permutations pair_query0041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0041
        543 41 5 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0041
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 41 43
        68 1 10 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 0 43
        65 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 41 8
        65 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2881 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 0 8
        68 1 37 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_0295 :
    rowColumnCheck integerGrams directData pair0543 295 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0295
    295 pair_query0295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0295
      8 43 4 37 0
      0 0 0 0
      pair_query0543.permutations pair_query0295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0295
        543 295 5 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0295
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 37 43
        64 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 4 43
        69 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 37 8
        69 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 4 8
        64 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_0358 :
    rowColumnCheck integerGrams directData pair0543 358 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0358
    358 pair_query0358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0358
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0358
      8 43 5 38 0
      0 0 0 0
      pair_query0543.permutations pair_query0358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0358
        543 358 5 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0358
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 38 43
        72 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 5 43
        77 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query0378
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 5 38 8
        77 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2886 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 5 8
        72 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2919 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_0420 :
    rowColumnCheck integerGrams directData pair0543 420 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0420
    420 pair_query0420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0420
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0420
      8 43 6 39 0
      0 0 0 0
      pair_query0543.permutations pair_query0420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0420
        543 420 5 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0420
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 39 43
        200 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 6 43
        205 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query0445
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 6 39 8
        205 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2887 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 6 8
        200 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_0481 :
    rowColumnCheck integerGrams directData pair0543 481 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0481
    481 pair_query0481.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0481
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0481
      8 43 7 40 0
      0 0 0 0
      pair_query0543.permutations pair_query0481.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0481
        543 481 5 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0481
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 40 43
        192 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 7 43
        197 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query0512
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 7 40 8
        197 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2888 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 7 8
        192 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_0543 :
    rowColumnCheck integerGrams directData pair0543 543 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0543
    543 pair_query0543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0543
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0543
      8 43 8 43 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0543.permutations pair_query0543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0543
        543 543 5 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0543
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 43 43
        0 0 8 43 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 8 43
        5 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 43 8
        5 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 8 8
        0 0 43 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2889 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0543_0768 :
    rowColumnCheck integerGrams directData pair0543 768 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair0768
    768 pair_query0768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0768
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair0768
      8 43 12 42 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0543.permutations pair_query0768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair0768
        543 768 5 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0768
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 42 43
        4 1 20 27 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 12 43
        1 1 5 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 42 8
        1 1 16 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2893 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 12 8
        4 1 37 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0543_1174 :
    rowColumnCheck integerGrams directData pair0543 1174 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair1174
    1174 pair_query1174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair1174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair1174
      8 43 20 44 0
      0 0 0 0
      pair_query0543.permutations pair_query1174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair1174
        543 1174 5 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query1174
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 44 43
        66 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 20 43
        71 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query1383
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 20 44 8
        71 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2901 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 20 8
        66 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_1476 :
    rowColumnCheck integerGrams directData pair0543 1476 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair1476
    1476 pair_query1476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair1476
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair1476
      8 43 27 45 0
      0 0 0 0
      pair_query0543.permutations pair_query1476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair1476
        543 1476 5 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query1476
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 45 43
        98 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 27 43
        103 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query1852
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 27 45 8
        103 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2908 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 27 8
        98 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2926 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_1729 :
    rowColumnCheck integerGrams directData pair0543 1729 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair1729
    1729 pair_query1729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair1729
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair1729
      8 43 34 46 0
      0 0 0 0
      pair_query0543.permutations pair_query1729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair1729
        543 1729 5 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query1729
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 46 43
        96 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 34 43
        101 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query2321
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 34 46 8
        101 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2915 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 34 8
        96 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_2082 :
    rowColumnCheck integerGrams directData pair0543 2082 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair2082
    2082 pair_query2082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2082
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair2082
      8 43 47 61 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0543.permutations pair_query2082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair2082
        543 2082 5 2 8 10 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2082
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 61 43
        85 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 47 43
        80 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 61 8
        80 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2928 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 47 8
        85 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0543_2148 :
    rowColumnCheck integerGrams directData pair0543 2148 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair2148
    2148 pair_query2148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2148
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair2148
      8 43 51 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0543.permutations pair_query2148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair2148
        543 2148 5 2 8 11 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2148
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 57 43
        81 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 51 43
        84 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0593 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 57 8
        84 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2932 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 51 8
        81 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2938 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0543_2169 :
    rowColumnCheck integerGrams directData pair0543 2169 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair2169
    2169 pair_query2169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair2169
      8 43 52 63 0
      0 0 0 0
      pair_query0543.permutations pair_query2169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair2169
        543 2169 5 2 8 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2169
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 63 43
        17 1 5 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 52 43
        20 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 63 8
        20 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 52 8
        17 1 26 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1055 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0543_2182 :
    rowColumnCheck integerGrams directData pair0543 2182 = true := by
  apply row_decoded_column integerGrams directData pair0543 pair2182
    2182 pair_query2182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2182
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0543 pair2182
      8 43 53 62 0
      0 0 0 0
      pair_query0543.permutations pair_query2182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0543 pair2182
        543 2182 5 2 8 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2182
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 62 43
        21 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 53 43
        16 1 5 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 62 8
        16 1 36 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 53 8
        21 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2943 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
