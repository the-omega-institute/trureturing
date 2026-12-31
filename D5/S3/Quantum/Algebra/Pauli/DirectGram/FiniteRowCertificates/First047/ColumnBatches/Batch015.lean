/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch015.coefficient_2083_0654
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2083_0654 :
    rowColumnCheck integerGrams directData pair2083 654 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0654
    654 pair_query0654.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0654
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0654
      47 62 10 39 0
      0 0 0 0
      pair_query2083.permutations pair_query0654.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0654
        2083 654 69 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0654
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 39 62
        221 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3159 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 10 62
        152 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 39 47
        152 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 10 47
        221 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_0711 :
    rowColumnCheck integerGrams directData pair2083 711 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0711
    711 pair_query0711.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0711
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0711
      47 62 11 40 0
      0 0 0 0
      pair_query2083.permutations pair_query0711.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0711
        2083 711 69 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0711
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 40 62
        213 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 11 62
        144 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 40 47
        144 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 11 47
        213 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_0767 :
    rowColumnCheck integerGrams directData pair2083 767 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0767
    767 pair_query0767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0767
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0767
      47 62 12 41 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2083.permutations pair_query0767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0767
        2083 767 69 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0767
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 41 62
        81 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 12 62
        20 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 41 47
        20 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 12 47
        81 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2083_1220 :
    rowColumnCheck integerGrams directData pair2083 1220 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair1220
    1220 pair_query1220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair1220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair1220
      47 62 21 44 0
      0 0 0 0
      pair_query2083.permutations pair_query1220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair1220
        2083 1220 69 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query1220
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 44 62
        87 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 21 62
        18 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 44 47
        18 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 21 47
        87 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_1515 :
    rowColumnCheck integerGrams directData pair2083 1515 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair1515
    1515 pair_query1515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair1515
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair1515
      47 62 28 45 0
      0 0 0 0
      pair_query2083.permutations pair_query1515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair1515
        2083 1515 69 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query1515
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 45 62
        119 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 28 62
        50 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 45 47
        50 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 28 47
        119 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_1761 :
    rowColumnCheck integerGrams directData pair2083 1761 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair1761
    1761 pair_query1761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair1761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair1761
      47 62 35 46 0
      0 0 0 0
      pair_query2083.permutations pair_query1761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair1761
        2083 1761 69 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query1761
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 35 46 62
        117 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3184 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 35 62
        48 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 46 47
        48 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 35 47
        117 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4200 ordered_query2392
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_2083 :
    rowColumnCheck integerGrams directData pair2083 2083 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair2083
    2083 pair_query2083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2083
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair2083
      47 62 47 62 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query2083.permutations pair_query2083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair2083
        2083 2083 69 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query2083
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 62 62
        0 0 47 62 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 47 62
        69 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 62 47
        69 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 47 47
        0 0 62 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4201 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_2083_2154 :
    rowColumnCheck integerGrams directData pair2083 2154 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair2154
    2154 pair_query2154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair2154
      47 62 51 63 0
      0 0 0 0
      pair_query2083.permutations pair_query2154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair2154
        2083 2154 69 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query2154
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 63 62
        4 1 8 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 51 62
        65 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 63 47
        65 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4205 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 51 47
        4 1 29 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_2163 :
    rowColumnCheck integerGrams directData pair2083 2163 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair2163
    2163 pair_query2163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2163
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair2163
      47 62 52 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query2083.permutations pair_query2163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair2163
        2083 2163 69 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query2163
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 57 62
        68 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 52 62
        1 1 20 25 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 57 47
        1 1 35 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 52 47
        68 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_2083_2181 :
    rowColumnCheck integerGrams directData pair2083 2181 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair2181
    2181 pair_query2181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair2181
      47 62 53 61 0
      0 0 0 0
      pair_query2083.permutations pair_query2181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair2181
        2083 2181 69 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query2181
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 61 62
        64 1 8 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 53 62
        5 2 20 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 61 47
        5 2 26 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 53 47
        64 1 29 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_0043 :
    rowColumnCheck integerGrams directData pair2084 43 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0043
    43 pair_query0043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0043
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0043
      47 63 0 43 0
      0 0 0 0
      pair_query2084.permutations pair_query0043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0043
        2084 43 65 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0043
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 43 63
        17 1 10 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 0 63
        80 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 43 47
        80 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 0 47
        17 1 36 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_0300 :
    rowColumnCheck integerGrams directData pair2084 300 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0300
    300 pair_query0300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0300
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0300
      47 63 4 42 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2084.permutations pair_query0300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0300
        2084 300 65 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0300
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 42 63
        21 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 4 63
        84 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 42 47
        84 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 4 47
        21 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2084_0541 :
    rowColumnCheck integerGrams directData pair2084 541 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0541
    541 pair_query0541.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0541
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0541
      47 63 8 41 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query2084.permutations pair_query0541.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0541
        2084 541 65 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0541
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 41 63
        85 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3157 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 8 63
        20 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3190 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 41 47
        20 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4229 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 8 47
        85 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_2084_0763 :
    rowColumnCheck integerGrams directData pair2084 763 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0763
    763 pair_query0763.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0763
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0763
      47 63 12 37 0
      0 0 0 0
      pair_query2084.permutations pair_query0763.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0763
        2084 763 65 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0763
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 37 63
        81 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 12 63
        16 1 20 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 37 47
        16 1 16 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 12 47
        81 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_0818 :
    rowColumnCheck integerGrams directData pair2084 818 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0818
    818 pair_query0818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0818
      47 63 13 38 0
      0 0 0 0
      pair_query2084.permutations pair_query0818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0818
        2084 818 65 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0818
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 38 63
        89 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query2609
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 13 63
        24 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 38 47
        24 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 38 13 47
        89 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4259 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_0872 :
    rowColumnCheck integerGrams directData pair2084 872 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0872
    872 pair_query0872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0872
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0872
      47 63 14 39 0
      0 0 0 0
      pair_query2084.permutations pair_query0872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0872
        2084 872 65 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0872
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 39 63
        217 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 14 63
        152 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 39 47
        152 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 14 47
        217 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4260 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_0925 :
    rowColumnCheck integerGrams directData pair2084 925 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair0925
    925 pair_query0925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair0925
      47 63 15 40 0
      0 0 0 0
      pair_query2084.permutations pair_query0925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair0925
        2084 925 65 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0925
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 40 63
        209 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query2743
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 15 63
        144 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 40 47
        144 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 40 15 47
        209 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4261 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_1265 :
    rowColumnCheck integerGrams directData pair2084 1265 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair1265
    1265 pair_query1265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair1265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair1265
      47 63 22 44 0
      0 0 0 0
      pair_query2084.permutations pair_query1265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair1265
        2084 1265 65 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query1265
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 44 63
        83 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query3011
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 22 63
        18 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 44 47
        18 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 44 22 47
        83 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4265 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_1553 :
    rowColumnCheck integerGrams directData pair2084 1553 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair1553
    1553 pair_query1553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair1553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair1553
      47 63 29 45 0
      0 0 0 0
      pair_query2084.permutations pair_query1553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair1553
        2084 1553 65 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query1553
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 45 63
        115 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 29 63
        50 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 45 47
        50 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 29 47
        115 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2084_1792 :
    rowColumnCheck integerGrams directData pair2084 1792 = true := by
  apply row_decoded_column integerGrams directData pair2084 pair1792
    1792 pair_query1792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair1792
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2084 pair1792
      47 63 36 46 0
      0 0 0 0
      pair_query2084.permutations pair_query1792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2084 pair1792
        2084 1792 65 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2084 pair_query1792
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 36 46 63
        113 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3185 ordered_query3145
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 36 63
        48 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 46 47
        48 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 46 36 47
        113 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4267 ordered_query2459
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
