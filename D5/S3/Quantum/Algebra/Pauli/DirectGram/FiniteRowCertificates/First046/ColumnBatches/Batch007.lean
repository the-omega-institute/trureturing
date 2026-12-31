/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch007.coefficient_2057_0190
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2057_0190 :
    rowColumnCheck integerGrams directData pair2057 190 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair0190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair0190
      46 56 2 59 0
      0 0 0 0
      pair_query2057.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair0190
        2057 190 16 1 19 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 2 59 56
        169 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3084 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 59 2 56
        185 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3141 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 59 46
        185 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3754 ordered_query3999
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 2 46
        169 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3811 ordered_query0180
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_0255 :
    rowColumnCheck integerGrams directData pair2057 255 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair0255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair0255
      46 56 3 60 0
      0 0 0 0
      pair_query2057.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair0255
        2057 255 16 1 19 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 3 60 56
        161 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3085 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 60 3 56
        177 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3142 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 60 46
        177 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query4066
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 3 46
        161 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3812 ordered_query0247
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_0319 :
    rowColumnCheck integerGrams directData pair2057 319 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair0319
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair0319
      46 56 4 61 0
      0 0 0 0
      pair_query2057.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair0319
        2057 319 16 1 19 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 61 56
        37 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 61 4 56
        53 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3143 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 61 46
        53 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query4133
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 4 46
        37 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3813 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_0562 :
    rowColumnCheck integerGrams directData pair2057 562 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair0562
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair0562
      46 56 8 62 0
      0 0 0 0
      pair_query2057.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair0562
        2057 562 16 1 19 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 62 56
        101 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3090 ordered_query4210
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 62 8 56
        117 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3144 ordered_query0592
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 8 62 46
        117 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3760 ordered_query4200
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 62 8 46
        101 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3814 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_0789 :
    rowColumnCheck integerGrams directData pair2057 789 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair0789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair0789
      46 56 12 63 0
      0 0 0 0
      pair_query2057.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair0789
        2057 789 16 1 19 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 63 56
        97 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query4277
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 63 12 56
        113 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3145 ordered_query0860
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 12 63 46
        113 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3764 ordered_query4267
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 63 12 46
        97 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3815 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_1000 :
    rowColumnCheck integerGrams directData pair2057 1000 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1000
      46 56 16 64 0
      0 0 0 0
      pair_query2057.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1000
        2057 1000 16 1 19 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 64 56
        35 2 19 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 16 56
        51 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3146 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 64 46
        51 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 16 46
        35 2 23 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3816 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_1330 :
    rowColumnCheck integerGrams directData pair2057 1330 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1330
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1330
      46 56 23 65 0
      0 0 0 0
      pair_query2057.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1330
        2057 1330 16 1 19 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 65 56
        3 2 19 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 23 56
        19 2 23 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3147 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 65 46
        19 2 19 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 23 46
        3 2 23 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_1611 :
    rowColumnCheck integerGrams directData pair2057 1611 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1611
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1611
      46 56 30 66 0
      0 0 0 0
      pair_query2057.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1611
        2057 1611 16 1 19 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 66 56
        1 1 19 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 30 56
        17 1 29 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 66 46
        17 1 19 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 30 46
        1 1 29 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2057_1823 :
    rowColumnCheck integerGrams directData pair2057 1823 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1823
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1823
      46 56 37 47 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2057.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1823
        2057 1823 16 1 19 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 47 56
        32 1 17 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3119 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 37 56
        48 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3129 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 47 46
        48 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3789 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 37 46
        32 1 18 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0727 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2057_1853 :
    rowColumnCheck integerGrams directData pair2057 1853 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1853
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1853
      46 56 38 48 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2057.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1853
        2057 1853 16 1 19 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 48 56
        40 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3120 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 48 38 56
        56 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3130 ordered_query2602
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 38 48 46
        56 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3790 ordered_query3262
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 38 46
        40 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3800 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2057_1882 :
    rowColumnCheck integerGrams directData pair2057 1882 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1882
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1882
      46 56 39 49 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2057.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1882
        2057 1882 16 1 19 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 49 56
        168 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3121 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 49 39 56
        184 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3131 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 49 46
        184 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3791 ordered_query3329
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 39 46
        168 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3801 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2057_1910 :
    rowColumnCheck integerGrams directData pair2057 1910 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1910
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1910
      46 56 40 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2057.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1910
        2057 1910 16 1 19 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 50 56
        160 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3122 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 50 40 56
        176 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3132 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 50 46
        176 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3792 ordered_query3396
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 40 46
        160 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3802 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2057_1937 :
    rowColumnCheck integerGrams directData pair2057 1937 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1937
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1937
      46 56 41 51 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2057.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1937
        2057 1937 16 1 19 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 51 56
        36 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3123 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 51 41 56
        52 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3133 ordered_query2803
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 41 51 46
        52 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3793 ordered_query3463
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 41 46
        36 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3803 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2057_1963 :
    rowColumnCheck integerGrams directData pair2057 1963 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1963
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1963
      46 56 42 52 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2057.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1963
        2057 1963 16 1 19 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 52 56
        100 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3124 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 52 42 56
        116 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3134 ordered_query2870
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 42 52 46
        116 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3794 ordered_query3530
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 42 46
        100 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3804 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2057_1988 :
    rowColumnCheck integerGrams directData pair2057 1988 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair1988
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair1988
      46 56 43 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2057.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair1988
        2057 1988 16 1 19 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 53 56
        96 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3125 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 53 43 56
        112 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3135 ordered_query2937
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 43 53 46
        112 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3795 ordered_query3597
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 43 46
        96 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3805 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2057_2012 :
    rowColumnCheck integerGrams directData pair2057 2012 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair2012
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair2012
      46 56 44 54 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2057.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair2012
        2057 2012 16 1 19 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 54 56
        34 1 37 28 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 44 56
        50 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 54 46
        50 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 44 46
        34 1 38 27 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1547 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2057_2035 :
    rowColumnCheck integerGrams directData pair2057 2035 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair2035
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair2035
      46 56 45 55 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2057.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair2035
        2057 2035 16 1 19 18 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 55 56
        2 1 37 28 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 45 56
        18 2 27 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3137 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 55 46
        18 2 23 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3797 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 45 46
        2 1 38 27 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1547 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2057_2057 :
    rowColumnCheck integerGrams directData pair2057 2057 = true := by
  apply row_decoded_column integerGrams directData pair2057 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2057 pair2057
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2057 pair2057
      46 56 46 56 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2057.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2057 pair2057
        2057 2057 16 1 19 19 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2057 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 56 56
        0 0 46 56 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 46 56
        16 1 39 39 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 56 46
        16 1 29 29 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 46 46
        0 0 56 46 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3798 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2058_0056 :
    rowColumnCheck integerGrams directData pair2058 56 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair0056
    56 pair_query0056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair0056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair0056
      46 57 0 56 0
      0 0 0 0
      pair_query2058.permutations pair_query0056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair0056
        2058 56 49 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query0056
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 56 57
        33 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3082 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 0 57
        16 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 56 46
        16 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 0 46
        33 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
