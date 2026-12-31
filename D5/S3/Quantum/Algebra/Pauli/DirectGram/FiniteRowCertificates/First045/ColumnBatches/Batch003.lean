/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch003.coefficient_2026_2276
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2026_2276 :
    rowColumnCheck integerGrams directData pair2026 2276 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair2276
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair2276
      45 46 65 66 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2026.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair2276
        2026 2276 2 1 17 19 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 66 46
        17 1 28 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 65 46
        19 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3081 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 66 45
        19 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 65 45
        17 1 29 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2027_0065 :
    rowColumnCheck integerGrams directData pair2027 65 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair0065
    65 pair_query0065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair0065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair0065
      45 47 0 65 0
      0 0 0 0
      pair_query2027.permutations pair_query0065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair0065
        2027 65 50 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query0065
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 65 47
        35 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 0 47
        17 1 28 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 65 45
        17 1 10 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 0 45
        35 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1002 :
    rowColumnCheck integerGrams directData pair2027 1002 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1002
    1002 pair_query1002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1002
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1002
      45 47 16 66 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2027.permutations pair_query1002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1002
        2027 1002 50 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1002
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 66 47
        33 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 16 47
        19 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 66 45
        19 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 16 45
        33 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3215 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2027_1322 :
    rowColumnCheck integerGrams directData pair2027 1322 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1322
    1322 pair_query1322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1322
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1322
      45 47 23 57 0
      0 0 0 0
      pair_query2027.permutations pair_query1322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1322
        2027 1322 50 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1322
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 57 47
        1 1 18 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 23 47
        51 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 57 45
        51 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 23 45
        1 1 20 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1366 :
    rowColumnCheck integerGrams directData pair2027 1366 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1366
    1366 pair_query1366.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1366
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1366
      45 47 24 58 0
      0 0 0 0
      pair_query2027.permutations pair_query1366.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1366
        2027 1366 50 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1366
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 58 47
        9 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 24 47
        59 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 58 45
        59 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 24 45
        9 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1409 :
    rowColumnCheck integerGrams directData pair2027 1409 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1409
    1409 pair_query1409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1409
      45 47 25 59 0
      0 0 0 0
      pair_query2027.permutations pair_query1409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1409
        2027 1409 50 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1409
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 59 47
        137 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 25 47
        187 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 59 45
        187 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 25 45
        137 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1451 :
    rowColumnCheck integerGrams directData pair2027 1451 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1451
    1451 pair_query1451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1451
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1451
      45 47 26 60 0
      0 0 0 0
      pair_query2027.permutations pair_query1451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1451
        2027 1451 50 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1451
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 60 47
        129 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 26 47
        179 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 60 45
        179 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 26 45
        129 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1492 :
    rowColumnCheck integerGrams directData pair2027 1492 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1492
    1492 pair_query1492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1492
      45 47 27 61 0
      0 0 0 0
      pair_query2027.permutations pair_query1492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1492
        2027 1492 50 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1492
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 61 47
        5 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 27 47
        55 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 61 45
        55 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 27 45
        5 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1532 :
    rowColumnCheck integerGrams directData pair2027 1532 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1532
    1532 pair_query1532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1532
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1532
      45 47 28 62 0
      0 0 0 0
      pair_query2027.permutations pair_query1532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1532
        2027 1532 50 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1532
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 62 47
        69 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 28 47
        119 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 62 45
        119 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 28 45
        69 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1571 :
    rowColumnCheck integerGrams directData pair2027 1571 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1571
    1571 pair_query1571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1571
      45 47 29 63 0
      0 0 0 0
      pair_query2027.permutations pair_query1571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1571
        2027 1571 50 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1571
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 63 47
        65 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 29 47
        115 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 63 45
        115 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 29 45
        65 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1609 :
    rowColumnCheck integerGrams directData pair2027 1609 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1609
    1609 pair_query1609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1609
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1609
      45 47 30 64 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2027.permutations pair_query1609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1609
        2027 1609 50 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1609
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 64 47
        3 2 18 25 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3045 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 30 47
        49 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 64 45
        49 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3179 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 30 45
        3 2 20 9 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3213 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2027_1831 :
    rowColumnCheck integerGrams directData pair2027 1831 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1831
    1831 pair_query1831.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1831
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1831
      45 47 37 55 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2027.permutations pair_query1831.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1831
        2027 1831 50 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1831
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 55 47
        34 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 37 47
        16 1 38 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 55 45
        16 1 20 28 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 37 45
        34 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2027_2014 :
    rowColumnCheck integerGrams directData pair2027 2014 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair2014
    2014 pair_query2014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair2014
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair2014
      45 47 44 56 0
      0 0 0 0
      pair_query2027.permutations pair_query2014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair2014
        2027 2014 50 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query2014
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 56 47
        32 1 27 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 44 47
        18 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 56 45
        18 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 44 45
        32 1 8 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_2027 :
    rowColumnCheck integerGrams directData pair2027 2027 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair2027
    2027 pair_query2027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair2027
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair2027
      45 47 45 47 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2027.permutations pair_query2027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair2027
        2027 2027 50 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query2027
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 47 47
        0 0 45 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 45 47
        50 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 47 45
        50 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 45 45
        0 0 47 45 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3194 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2027_2055 :
    rowColumnCheck integerGrams directData pair2027 2055 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair2055
    2055 pair_query2055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair2055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair2055
      45 47 46 54 0
      0 0 0 0
      pair_query2027.permutations pair_query2055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair2055
        2027 2055 50 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query2055
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 54 47
        2 1 27 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 46 47
        48 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 54 45
        48 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 46 45
        2 1 8 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_0131 :
    rowColumnCheck integerGrams directData pair2028 131 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair0131
    131 pair_query0131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair0131
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair0131
      45 48 1 65 0
      0 0 0 0
      pair_query2028.permutations pair_query0131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair0131
        2028 131 58 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query0131
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 65 48
        43 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 1 48
        17 1 28 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 65 45
        17 1 11 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 1 45
        43 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_1052 :
    rowColumnCheck integerGrams directData pair2028 1052 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1052
    1052 pair_query1052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1052
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1052
      45 48 17 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2028.permutations pair_query1052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1052
        2028 1052 58 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1052
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 66 48
        41 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3032 ordered_query4470
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 17 48
        19 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 66 45
        19 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 66 17 45
        41 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3282 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2028_1323 :
    rowColumnCheck integerGrams directData pair2028 1323 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1323
    1323 pair_query1323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1323
      45 48 23 58 0
      0 0 0 0
      pair_query2028.permutations pair_query1323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1323
        2028 1323 58 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1323
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 58 48
        1 1 18 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0751 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 23 48
        59 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 58 45
        59 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 23 45
        1 1 21 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0848 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_1365 :
    rowColumnCheck integerGrams directData pair2028 1365 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1365
    1365 pair_query1365.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1365
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1365
      45 48 24 57 0
      0 0 0 0
      pair_query2028.permutations pair_query1365.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1365
        2028 1365 58 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1365
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 57 48
        9 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 24 48
        51 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 57 45
        51 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 24 45
        9 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
