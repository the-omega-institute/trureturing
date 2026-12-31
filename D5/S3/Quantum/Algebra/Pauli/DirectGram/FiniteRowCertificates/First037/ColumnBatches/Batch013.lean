/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch013.coefficient_1825_0253
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1825_0253 :
    rowColumnCheck integerGrams directData pair1825 253 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0253
    253 pair_query0253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0253
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0253
      37 49 3 58 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1825.permutations pair_query0253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0253
        1825 253 152 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0253
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 58 49
        129 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 3 49
        25 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 58 37
        25 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 3 37
        129 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1825_0442 :
    rowColumnCheck integerGrams directData pair1825 442 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0442
    442 pair_query0442.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0442
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0442
      37 49 6 61 0
      0 0 0 0
      pair_query1825.permutations pair_query0442.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0442
        1825 442 152 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0442
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 61 49
        141 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2485 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 6 49
        21 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 61 37
        21 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 6 37
        141 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_0677 :
    rowColumnCheck integerGrams directData pair1825 677 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0677
    677 pair_query0677.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0677
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0677
      37 49 10 62 0
      0 0 0 0
      pair_query1825.permutations pair_query0677.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0677
        1825 677 152 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0677
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 62 49
        205 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2489 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 10 49
        85 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 62 37
        85 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 10 37
        205 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3345 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_0896 :
    rowColumnCheck integerGrams directData pair1825 896 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair0896
    896 pair_query0896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0896
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair0896
      37 49 14 63 0
      0 0 0 0
      pair_query1825.permutations pair_query0896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair0896
        1825 896 152 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0896
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 63 49
        201 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 14 49
        81 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 63 37
        81 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 14 37
        201 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_1099 :
    rowColumnCheck integerGrams directData pair1825 1099 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1099
    1099 pair_query1099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1099
      37 49 18 64 0
      0 0 0 0
      pair_query1825.permutations pair_query1099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1099
        1825 1099 152 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1099
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 64 49
        139 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 18 49
        19 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 64 37
        19 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 18 37
        139 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3347 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_1415 :
    rowColumnCheck integerGrams directData pair1825 1415 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1415
    1415 pair_query1415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1415
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1415
      37 49 25 65 0
      0 0 0 0
      pair_query1825.permutations pair_query1415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1415
        1825 1415 152 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1415
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 65 49
        171 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 25 49
        51 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 65 37
        51 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 25 37
        171 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_1682 :
    rowColumnCheck integerGrams directData pair1825 1682 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1682
    1682 pair_query1682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1682
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1682
      37 49 32 66 0
      0 0 0 0
      pair_query1825.permutations pair_query1682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1682
        1825 1682 152 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1682
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 66 49
        169 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 32 49
        49 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 66 37
        49 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 32 37
        169 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_1825 :
    rowColumnCheck integerGrams directData pair1825 1825 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1825
    1825 pair_query1825.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1825
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1825
      37 49 37 49 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1825.permutations pair_query1825.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1825
        1825 1825 152 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1825
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 49 49
        0 0 37 49 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 37 49
        152 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 49 37
        152 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 37 37
        0 0 49 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3320 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1825_1855 :
    rowColumnCheck integerGrams directData pair1825 1855 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1855
    1855 pair_query1855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1855
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1855
      37 49 38 50 0
      0 0 0 0
      pair_query1825.permutations pair_query1855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1855
        1825 1855 152 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1855
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 50 49
        8 1 7 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 38 49
        144 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 50 37
        144 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 38 37
        8 1 28 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1825_1880 :
    rowColumnCheck integerGrams directData pair1825 1880 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1880
    1880 pair_query1880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1880
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1880
      37 49 39 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1825.permutations pair_query1880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1880
        1825 1880 152 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1880
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 47 49
        136 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 39 49
        16 1 30 32 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 47 37
        16 1 22 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 39 37
        136 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1825_1908 :
    rowColumnCheck integerGrams directData pair1825 1908 = true := by
  apply row_decoded_column integerGrams directData pair1825 pair1908
    1908 pair_query1908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1908
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1825 pair1908
      37 49 40 48 0
      0 0 0 0
      pair_query1825.permutations pair_query1908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1825 pair1908
        1825 1908 152 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1908
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 48 49
        128 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 40 49
        24 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 48 37
        24 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 40 37
        128 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1826_0060 :
    rowColumnCheck integerGrams directData pair1826 60 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0060
    60 pair_query0060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0060
      37 50 0 60 0
      0 0 0 0
      pair_query1826.permutations pair_query0060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0060
        1826 60 144 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0060
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 60 50
        1 1 10 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 0 50
        145 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 60 37
        145 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 0 37
        1 1 23 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0920 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1826_0125 :
    rowColumnCheck integerGrams directData pair1826 125 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0125
    125 pair_query0125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0125
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0125
      37 50 1 59 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1826.permutations pair_query0125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0125
        1826 125 144 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0125
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 59 50
        9 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 1 50
        153 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 59 37
        153 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 1 37
        9 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1826_0189 :
    rowColumnCheck integerGrams directData pair1826 189 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0189
    189 pair_query0189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0189
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0189
      37 50 2 58 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1826.permutations pair_query0189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0189
        1826 189 144 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0189
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 58 50
        137 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2481 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 2 50
        25 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2537 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 58 37
        25 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3352 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 2 37
        137 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1826_0252 :
    rowColumnCheck integerGrams directData pair1826 252 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0252
    252 pair_query0252.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0252
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0252
      37 50 3 57 0
      0 0 0 0
      pair_query1826.permutations pair_query0252.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0252
        1826 252 144 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0252
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 57 50
        129 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 3 50
        17 1 20 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0803 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 57 37
        17 1 13 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 3 37
        129 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1826_0502 :
    rowColumnCheck integerGrams directData pair1826 502 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0502
    502 pair_query0502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0502
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0502
      37 50 7 61 0
      0 0 0 0
      pair_query1826.permutations pair_query0502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0502
        1826 502 144 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0502
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 61 50
        133 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2486 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 7 50
        21 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 61 37
        21 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3357 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 7 37
        133 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3411 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1826_0733 :
    rowColumnCheck integerGrams directData pair1826 733 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0733
    733 pair_query0733.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0733
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0733
      37 50 11 62 0
      0 0 0 0
      pair_query1826.permutations pair_query0733.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0733
        1826 733 144 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0733
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 62 50
        197 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2490 ordered_query4204
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 11 50
        85 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 62 37
        85 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3361 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 62 11 37
        197 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3412 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1826_0948 :
    rowColumnCheck integerGrams directData pair1826 948 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair0948
    948 pair_query0948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair0948
      37 50 15 63 0
      0 0 0 0
      pair_query1826.permutations pair_query0948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair0948
        1826 948 144 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0948
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 63 50
        193 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query4271
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 15 50
        81 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 63 37
        81 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3365 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 63 15 37
        193 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3413 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1826_1147 :
    rowColumnCheck integerGrams directData pair1826 1147 = true := by
  apply row_decoded_column integerGrams directData pair1826 pair1147
    1147 pair_query1147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1147
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1826 pair1147
      37 50 19 64 0
      0 0 0 0
      pair_query1826.permutations pair_query1147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1826 pair1147
        1826 1147 144 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1826 pair_query1147
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 64 50
        131 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 19 50
        19 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 64 37
        19 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 19 37
        131 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3414 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
