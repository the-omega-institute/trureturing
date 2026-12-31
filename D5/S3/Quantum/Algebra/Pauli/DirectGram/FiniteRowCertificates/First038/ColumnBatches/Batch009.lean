/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch009.coefficient_1853_0057
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1853_0057 :
    rowColumnCheck integerGrams directData pair1853 57 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0057
      38 48 0 57 0
      0 0 0 0
      pair_query1853.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0057
        1853 57 16 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 57 48
        9 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2546 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 57 0 48
        25 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2603 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 57 38
        25 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3216 ordered_query3857
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 0 38
        9 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_0124 :
    rowColumnCheck integerGrams directData pair1853 124 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0124
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0124
      38 48 1 58 0
      0 0 0 0
      pair_query1853.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0124
        1853 124 16 1 11 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 58 48
        1 1 11 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 1 48
        17 1 21 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 58 38
        17 1 11 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 1 38
        1 1 21 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_0190 :
    rowColumnCheck integerGrams directData pair1853 190 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0190
      38 48 2 59 0
      0 0 0 0
      pair_query1853.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0190
        1853 190 16 1 11 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 59 48
        129 2 19 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 59 2 48
        145 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2605 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 59 38
        145 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query3991
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 2 38
        129 2 23 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3275 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_0255 :
    rowColumnCheck integerGrams directData pair1853 255 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0255
      38 48 3 60 0
      0 0 0 0
      pair_query1853.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0255
        1853 255 16 1 11 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 60 48
        137 2 18 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 3 48
        153 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2606 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 60 38
        153 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3219 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 3 38
        137 2 22 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_0319 :
    rowColumnCheck integerGrams directData pair1853 319 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0319
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0319
      38 48 4 61 0
      0 0 0 0
      pair_query1853.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0319
        1853 319 16 1 11 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 61 48
        13 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 61 4 48
        29 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2607 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 61 38
        29 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query4125
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 4 38
        13 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3277 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_0562 :
    rowColumnCheck integerGrams directData pair1853 562 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0562
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0562
      38 48 8 62 0
      0 0 0 0
      pair_query1853.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0562
        1853 562 16 1 11 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 62 48
        77 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2554 ordered_query4202
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 62 8 48
        93 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2608 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 62 38
        93 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query4192
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 62 8 38
        77 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3278 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_0789 :
    rowColumnCheck integerGrams directData pair1853 789 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair0789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair0789
      38 48 12 63 0
      0 0 0 0
      pair_query1853.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair0789
        1853 789 16 1 11 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 63 48
        73 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2558 ordered_query4269
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 63 12 48
        89 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2609 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 63 38
        89 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3228 ordered_query4259
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 63 12 38
        73 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3279 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_1000 :
    rowColumnCheck integerGrams directData pair1853 1000 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1000
      38 48 16 64 0
      0 0 0 0
      pair_query1853.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1000
        1853 1000 16 1 11 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 64 48
        11 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2562 ordered_query4336
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 64 16 48
        27 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2610 ordered_query1120
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 16 64 38
        27 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3232 ordered_query4326
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 64 16 38
        11 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3280 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_1330 :
    rowColumnCheck integerGrams directData pair1853 1330 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1330
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1330
      38 48 23 65 0
      0 0 0 0
      pair_query1853.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1330
        1853 1330 16 1 11 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 65 48
        43 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2569 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 65 23 48
        59 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2611 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 65 38
        59 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query4393
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 23 38
        43 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_1611 :
    rowColumnCheck integerGrams directData pair1853 1611 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1611
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1611
      38 48 30 66 0
      0 0 0 0
      pair_query1853.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1611
        1853 1611 16 1 11 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 30 66 48
        41 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2576 ordered_query4470
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 66 30 48
        57 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2612 ordered_query2058
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 30 66 38
        57 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3246 ordered_query4460
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 66 30 38
        41 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3282 ordered_query2048
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1853_1823 :
    rowColumnCheck integerGrams directData pair1853 1823 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1823
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1823
      38 48 37 47 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1853.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1823
        1853 1823 16 1 11 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 47 48
        8 1 17 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2583 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 37 48
        24 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2593 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 47 38
        24 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3253 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 37 38
        8 1 18 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3263 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0727 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1853_1853 :
    rowColumnCheck integerGrams directData pair1853 1853 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1853
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1853
      38 48 38 48 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1853.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1853
        1853 1853 16 1 11 11 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 48 48
        0 0 38 48 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 38 48
        16 1 31 31 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 48 38
        16 1 21 21 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 38 38
        0 0 48 38 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3254 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1853_1882 :
    rowColumnCheck integerGrams directData pair1853 1882 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1882
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1882
      38 48 39 49 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1853.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1882
        1853 1882 16 1 11 12 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 49 48
        128 1 37 28 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 39 48
        144 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 49 38
        144 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3255 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 39 38
        128 1 38 27 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1547 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1853_1910 :
    rowColumnCheck integerGrams directData pair1853 1910 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1910
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1910
      38 48 40 50 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1853.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1910
        1853 1910 16 1 11 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 50 48
        136 1 27 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 40 48
        152 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2596 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 50 38
        152 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3256 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 40 38
        136 1 28 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1853_1937 :
    rowColumnCheck integerGrams directData pair1853 1937 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1937
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1937
      38 48 41 51 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1853.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1937
        1853 1937 16 1 11 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 51 48
        12 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2587 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 51 41 48
        28 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2597 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 51 38
        28 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3257 ordered_query3455
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 41 38
        12 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3267 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1853_1963 :
    rowColumnCheck integerGrams directData pair1853 1963 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1963
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1963
      38 48 42 52 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1853.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1963
        1853 1963 16 1 11 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 52 48
        76 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2588 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 52 42 48
        92 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2598 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 52 38
        92 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3258 ordered_query3522
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 42 38
        76 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3268 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1853_1988 :
    rowColumnCheck integerGrams directData pair1853 1988 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair1988
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair1988
      38 48 43 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1853.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair1988
        1853 1988 16 1 11 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 53 48
        72 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2589 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 53 43 48
        88 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2599 ordered_query2929
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 43 53 38
        88 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3259 ordered_query3589
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 43 38
        72 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3269 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1853_2012 :
    rowColumnCheck integerGrams directData pair1853 2012 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair2012
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair2012
      38 48 44 54 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1853.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair2012
        1853 2012 16 1 11 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 54 48
        10 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2590 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 54 44 48
        26 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2600 ordered_query2996
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 44 54 38
        26 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3260 ordered_query3656
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 44 38
        10 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3270 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1853_2035 :
    rowColumnCheck integerGrams directData pair1853 2035 = true := by
  apply row_decoded_column integerGrams directData pair1853 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1853 pair2035
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1853 pair2035
      38 48 45 55 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1853.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1853 pair2035
        1853 2035 16 1 11 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1853 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 55 48
        42 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2591 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 55 45 48
        58 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2601 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 55 38
        58 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3261 ordered_query3723
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 45 38
        42 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3271 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
