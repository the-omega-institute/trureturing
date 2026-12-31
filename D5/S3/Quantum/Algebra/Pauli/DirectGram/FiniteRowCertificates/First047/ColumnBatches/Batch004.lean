/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch004.coefficient_2082_1729
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2082_1729 :
    rowColumnCheck integerGrams directData pair2082 1729 = true :=
  row_decoded_column integerGrams directData pair2082 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair1729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair1729 47 61 34 46 0 0 0 0 0 pair_query2082.permutations pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair1729 2082 1729 5 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 34
    46 61 53 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query3143 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 46 34 61 48 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2339 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 34 46 47 48 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4121 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 46 34 47 53 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4133 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_2082 :
    rowColumnCheck integerGrams directData pair2082 2082 = true :=
  row_decoded_column integerGrams directData pair2082 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2082 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2082 pair2082 47 61 47 61 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2082.permutations
    pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData pair2082 pair2082 2082 2082 5 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2082
    pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 61 61 0 0 47 61 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3210 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 61 47 61 5 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3210 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 61 47 5 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query4134 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    61 47 47 0 0 61 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4148 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4134 (by decide +kernel) )) scalar047_03)

theorem coefficient_2082_2148 :
    rowColumnCheck integerGrams directData pair2082 2148 = true :=
  row_decoded_column integerGrams directData pair2082 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2148 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2082 pair2148 47 61 51 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2082.permutations
    pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData pair2082 pair2148 2082 2148 5 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query2082
    pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 57 61 4 1 8 9 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query3200 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    57 51 61 1 1 20 24 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0824 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 57 47 1 1 34 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query4138 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 57 51 47 4 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4144 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2082_2169 :
    rowColumnCheck integerGrams directData pair2082 2169 = true :=
  row_decoded_column integerGrams directData pair2082 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2169 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair2169 47 61 52 63 0 0 0 0 0 pair_query2082.permutations pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair2169 2082 2169 5 2 10 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    52 63 61 68 1 8 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 63 52 61 65 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3212 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 63 47 65 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4139 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 52 47 68 1 29 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4150 ordered_query3531
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_2182 :
    rowColumnCheck integerGrams directData pair2082 2182 = true :=
  row_decoded_column integerGrams directData pair2082 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair2182 47 61 53 62 0 0 0 0 0 pair_query2082.permutations pair_query2182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair2182 2082 2182 5 2 10 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query2182 holo_map005 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    53 62 61 64 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 62 53 61 69 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3211 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 62 47 69 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4140 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 53 47 64 1 39 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4149 ordered_query3598
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_0042 :
    rowColumnCheck integerGrams directData pair2083 42 = true :=
  row_decoded_column integerGrams directData pair2083 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair0042 47 62 0 42 0 0 0 0 0 pair_query2083.permutations pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair0042 2083 42 69 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0
    42 62 17 1 10 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0425 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 0 62 84 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 42 47 84 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4154 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 0 47 17 1 35 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4196 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1400 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_0301 :
    rowColumnCheck integerGrams directData pair2083 301 = true :=
  row_decoded_column integerGrams directData pair2083 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0301 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2083 pair0301 47 62 4 43 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2083.permutations
    pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData pair2083 pair0301 2083 301 69 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2083
    pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 43 62 21 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3153 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    43 4 62 80 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3192 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 43 47 80 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query4158 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 43 4 47 21 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4197 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_00)

theorem coefficient_2083_0537 :
    rowColumnCheck integerGrams directData pair2083 537 = true :=
  row_decoded_column integerGrams directData pair2083 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0537 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair0537 47 62 8 37 0 0 0 0 0 pair_query2083.permutations pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair0537 2083 537 69 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8
    37 62 85 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 8 62 16 1 20 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 37 47 16 1 15 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4162 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 8 47 85 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4191 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_0596 :
    rowColumnCheck integerGrams directData pair2083 596 = true :=
  row_decoded_column integerGrams directData pair2083 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0596 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair0596 47 62 9 38 0 0 0 0 0 pair_query2083.permutations pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair0596 2083 596 69 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9
    38 62 93 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 9 62 24 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 38 47 24 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4163 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 9 47 93 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4192 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_0654 :
    rowColumnCheck integerGrams directData pair2083 654 = true :=
  row_decoded_column integerGrams directData pair2083 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0654 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair0654 47 62 10 39 0 0 0 0 0 pair_query2083.permutations pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair0654 2083 654 69 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10
    39 62 221 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 10 62 152 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 39 47 152 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4164 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 10 47 221 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4193 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_0711 :
    rowColumnCheck integerGrams directData pair2083 711 = true :=
  row_decoded_column integerGrams directData pair2083 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0711 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair0711 47 62 11 40 0 0 0 0 0 pair_query2083.permutations pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair0711 2083 711 69 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11
    40 62 213 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 11 62 144 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 40 47 144 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4165 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 11 47 213 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4194 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_0767 :
    rowColumnCheck integerGrams directData pair2083 767 = true :=
  row_decoded_column integerGrams directData pair2083 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0767 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083
    pair0767 47 62 12 41 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2083.permutations pair_query0767.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2083 pair0767 2083 767 69 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0767 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 41 62 81 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3161 ordered_query2809 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 12 62 20 2 20 9 28
    (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3190 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 41 47 20 2 18 25 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4166
    ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 41 12 47 81 2 26 1 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4195 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) )) scalar047_01)

theorem coefficient_2083_1220 :
    rowColumnCheck integerGrams directData pair2083 1220 = true :=
  row_decoded_column integerGrams directData pair2083 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair1220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair1220 47 62 21 44 0 0 0 0 0 pair_query2083.permutations pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair1220 2083 1220 69 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    21 44 62 87 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query3010 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 21 62 18 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1469 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 21 44 47 18 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4175 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 44 21 47 87 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4198 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_1515 :
    rowColumnCheck integerGrams directData pair2083 1515 = true :=
  row_decoded_column integerGrams directData pair2083 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair1515 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair1515 47 62 28 45 0 0 0 0 0 pair_query2083.permutations pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair1515 2083 1515 69 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    28 45 62 119 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query3077 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 28 62 50 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1938 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 28 45 47 50 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4182 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 45 28 47 119 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4199 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_1761 :
    rowColumnCheck integerGrams directData pair2083 1761 = true :=
  row_decoded_column integerGrams directData pair2083 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair1761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair1761 47 62 35 46 0 0 0 0 0 pair_query2083.permutations pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair1761 2083 1761 69 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    35 46 62 117 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 46 35 62 48 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 35 46 47 48 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4189 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 46 35 47 117 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4200 ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_2083 :
    rowColumnCheck integerGrams directData pair2083 2083 = true :=
  row_decoded_column integerGrams directData pair2083 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2083 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2083 pair2083 47 62 47 62 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2083.permutations
    pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData pair2083 pair2083 2083 2083 69 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2083
    pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 62 62 0 0 47 62 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3211 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 62 47 62 69 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3211 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 62 47 69 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query4201 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    62 47 47 0 0 62 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4216 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4201 (by decide +kernel) )) scalar047_03)

theorem coefficient_2083_2154 :
    rowColumnCheck integerGrams directData pair2083 2154 = true :=
  row_decoded_column integerGrams directData pair2083 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair2154 47 62 51 63 0 0 0 0 0 pair_query2083.permutations pair_query2154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair2154 2083 2154 69 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query2154 holo_map069 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 51 63 62 4 1 8 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 63 51 62 65 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3212 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 51 63 47 65 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4205 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 51 47 4 1 29 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query3464 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2083_2163 :
    rowColumnCheck integerGrams directData pair2083 2163 = true :=
  row_decoded_column integerGrams directData pair2083 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2163 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2083 pair2163 47 62 52 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2083.permutations
    pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData pair2083 pair2163 2083 2163 69 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2083 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 57 62 68 1 8 9 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3201 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 57 52 62 1 1 20 25 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3546
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 57 47 1 1 35 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4206 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 52 47 68 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4211
    ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2083_2181 :
    rowColumnCheck integerGrams directData pair2083 2181 = true :=
  row_decoded_column integerGrams directData pair2083 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair2181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2083 pair2181 47 62 53 61 0 0 0 0 0 pair_query2083.permutations pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2083 pair2181 2083 2181 69 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2083 pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 53 61 62 64 1 8 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 61 53 62 5 2 20 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 61 47 5 2 26 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4207 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 53 47 64 1 29 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query3598
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_0043 :
    rowColumnCheck integerGrams directData pair2084 43 = true :=
  row_decoded_column integerGrams directData pair2084 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0043 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair0043 47 63 0 43 0 0 0 0 0 pair_query2084.permutations pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair0043 2084 43 65 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0
    43 63 17 1 10 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 0 63 80 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 43 47 80 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4221 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 0 47 17 1 36 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4264 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_0300 :
    rowColumnCheck integerGrams directData pair2084 300 = true :=
  row_decoded_column integerGrams directData pair2084 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0300 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084
    pair0300 47 63 4 42 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2084.permutations pair_query0300.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2084 pair0300 2084 300 65 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0300 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 42 63 21 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3153 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 4 63 84 2 20 8 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3191 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 42 47 84 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4225
    ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 4 47 21 2 27 1 28
    (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4263 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757
    (by decide +kernel) )) scalar047_01)

theorem coefficient_2084_0541 :
    rowColumnCheck integerGrams directData pair2084 541 = true :=
  row_decoded_column integerGrams directData pair2084 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0541 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2084 pair0541 47 63 8 41 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2084.permutations
    pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData pair2084 pair0541 2084 541 65 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2084
    pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 41 63 85 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3157 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    41 8 63 20 2 20 8 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3190 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 41 47 20 2 19 25 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query4229 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 41 8 47 85 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4262 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_2084_0763 :
    rowColumnCheck integerGrams directData pair2084 763 = true :=
  row_decoded_column integerGrams directData pair2084 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0763 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair0763 47 63 12 37 0 0 0 0 0 pair_query2084.permutations pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair0763 2084 763 65 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12
    37 63 81 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 12 63 16 1 20 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 37 47 16 1 16 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4233 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 12 47 81 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4258 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_0818 :
    rowColumnCheck integerGrams directData pair2084 818 = true :=
  row_decoded_column integerGrams directData pair2084 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair0818 47 63 13 38 0 0 0 0 0 pair_query2084.permutations pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair0818 2084 818 65 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13
    38 63 89 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 13 63 24 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 38 47 24 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4234 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 13 47 89 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4259 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_0872 :
    rowColumnCheck integerGrams directData pair2084 872 = true :=
  row_decoded_column integerGrams directData pair2084 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0872 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair0872 47 63 14 39 0 0 0 0 0 pair_query2084.permutations pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair0872 2084 872 65 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14
    39 63 217 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 14 63 152 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 39 47 152 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4235 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 14 47 217 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4260 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_0925 :
    rowColumnCheck integerGrams directData pair2084 925 = true :=
  row_decoded_column integerGrams directData pair2084 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair0925 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair0925 47 63 15 40 0 0 0 0 0 pair_query2084.permutations pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair0925 2084 925 65 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15
    40 63 209 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 15 63 144 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 40 47 144 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4236 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 15 47 209 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4261 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_1265 :
    rowColumnCheck integerGrams directData pair2084 1265 = true :=
  row_decoded_column integerGrams directData pair2084 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair1265 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair1265 47 63 22 44 0 0 0 0 0 pair_query2084.permutations pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair1265 2084 1265 65 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    22 44 63 83 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query3011 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 22 63 18 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 22 44 47 18 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4243 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 44 22 47 83 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4265 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_1553 :
    rowColumnCheck integerGrams directData pair2084 1553 = true :=
  row_decoded_column integerGrams directData pair2084 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair1553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair1553 47 63 29 45 0 0 0 0 0 pair_query2084.permutations pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair1553 2084 1553 65 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    29 45 63 115 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query3078 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 29 63 50 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query2006 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 29 45 47 50 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4250 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 45 29 47 115 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4266 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_1792 :
    rowColumnCheck integerGrams directData pair2084 1792 = true :=
  row_decoded_column integerGrams directData pair2084 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair1792 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair1792 47 63 36 46 0 0 0 0 0 pair_query2084.permutations pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair1792 2084 1792 65 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    36 46 63 113 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query3145 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 46 36 63 48 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36 46 47 48 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4257 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 46 36 47 113 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4267 ordered_query2459 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_2084 :
    rowColumnCheck integerGrams directData pair2084 2084 = true :=
  row_decoded_column integerGrams directData pair2084 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair2084 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2084 pair2084 47 63 47 63 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2084.permutations
    pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData pair2084 pair2084 2084 2084 65 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2084
    pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 63 63 0 0 47 63 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3212 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 63 47 63 65 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3212 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 63 47 65 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query4268 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    63 47 47 0 0 63 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4284 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4268 (by decide +kernel) )) scalar047_03)

theorem coefficient_2084_2153 :
    rowColumnCheck integerGrams directData pair2084 2153 = true :=
  row_decoded_column integerGrams directData pair2084 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair2153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair2153 47 63 51 62 0 0 0 0 0 pair_query2084.permutations pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair2153 2084 2153 65 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 51 62 63 4 1 8 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 62 51 63 69 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3211 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 62 47 69 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4272 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 51 47 4 1 39 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query3464 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_2167 :
    rowColumnCheck integerGrams directData pair2084 2167 = true :=
  row_decoded_column integerGrams directData pair2084 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair2167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2084 pair2167 47 63 52 61 0 0 0 0 0 pair_query2084.permutations pair_query2167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2084 pair2167 2084 2167 65 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2084 pair_query2167 holo_map065 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 52 61 63 68 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 61 52 63 5 2 20 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 52 61 47 5 2 27 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4273 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 52 47 68 1 39 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query3531
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2084_2177 :
    rowColumnCheck integerGrams directData pair2084 2177 = true :=
  row_decoded_column integerGrams directData pair2084 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2084 pair2177 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2084 pair2177 47 63 53 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2084.permutations
    pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData pair2084 pair2177 2084 2177 65 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2084 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 57 63 64 1 8 9 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3202 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 57 53 63 1 1 20 26 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3614
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 57 47 1 1 36 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4274 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 53 47 64 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4278
    ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2085_0044 :
    rowColumnCheck integerGrams directData pair2085 44 = true :=
  row_decoded_column integerGrams directData pair2085 pair0044 44 pair_query0044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair0044 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair0044 47 64 0 44 0 0 0 0 0 pair_query2085.permutations pair_query0044.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair0044 2085 44 3 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query0044 holo_map003 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 44
    64 17 1 10 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 0 64 18 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query0064 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 44 47 18 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4288 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 0 47 17 1 37 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4332 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_0973 :
    rowColumnCheck integerGrams directData pair2085 973 = true :=
  row_decoded_column integerGrams directData pair2085 pair0973 973 pair_query0973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair0973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair0973 47 64 16 37 0 0 0 0 0 pair_query2085.permutations pair_query0973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair0973 2085 973 3 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query0973 holo_map003 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16
    37 64 19 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3165 ordered_query2543 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 16 64 16 1 20 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 37 47 16 1 17 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4304 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 16 47 19 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4325 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1024 :
    rowColumnCheck integerGrams directData pair2085 1024 = true :=
  row_decoded_column integerGrams directData pair2085 pair1024 1024 pair_query1024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1024 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair1024 47 64 17 38 0 0 0 0 0 pair_query2085.permutations pair_query1024.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair1024 2085 1024 3 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1024 holo_map003 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 17
    38 64 27 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3166 ordered_query2610 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 17 64 24 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 38 47 24 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4305 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 38 17 47 27 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4326 ordered_query1186 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1074 :
    rowColumnCheck integerGrams directData pair2085 1074 = true :=
  row_decoded_column integerGrams directData pair2085 pair1074 1074 pair_query1074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair1074 47 64 18 39 0 0 0 0 0 pair_query2085.permutations pair_query1074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair1074 2085 1074 3 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1074 holo_map003 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 18
    39 64 155 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3167 ordered_query2677 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 18 64 152 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 39 47 152 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4306 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 39 18 47 155 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4327 ordered_query1253 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1123 :
    rowColumnCheck integerGrams directData pair2085 1123 = true :=
  row_decoded_column integerGrams directData pair2085 pair1123 1123 pair_query1123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1123 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair1123 47 64 19 40 0 0 0 0 0 pair_query2085.permutations pair_query1123.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair1123 2085 1123 3 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1123 holo_map003 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 19
    40 64 147 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3168 ordered_query2744 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 19 64 144 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 40 47 144 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4307 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 40 19 47 147 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4328 ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1171 :
    rowColumnCheck integerGrams directData pair2085 1171 = true :=
  row_decoded_column integerGrams directData pair2085 pair1171 1171 pair_query1171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1171 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair1171 47 64 20 41 0 0 0 0 0 pair_query2085.permutations pair_query1171.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair1171 2085 1171 3 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1171 holo_map003 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20
    41 64 23 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 20 64 20 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 41 47 20 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4308 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 20 47 23 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4329 ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1218 :
    rowColumnCheck integerGrams directData pair2085 1218 = true :=
  row_decoded_column integerGrams directData pair2085 pair1218 1218 pair_query1218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1218 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair1218 47 64 21 42 0 0 0 0 0 pair_query2085.permutations pair_query1218.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair1218 2085 1218 3 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1218 holo_map003 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21
    42 64 87 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query2878 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 21 64 84 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 42 47 84 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4309 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 42 21 47 87 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4330 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1264 :
    rowColumnCheck integerGrams directData pair2085 1264 = true :=
  row_decoded_column integerGrams directData pair2085 pair1264 1264 pair_query1264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair1264 47 64 22 43 0 0 0 0 0 pair_query2085.permutations pair_query1264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair1264 2085 1264 3 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1264 holo_map003 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22
    43 64 83 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query2945 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 22 64 80 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22 43 47 80 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4310 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 43 22 47 83 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4331 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_1311 :
    rowColumnCheck integerGrams directData pair2085 1311 = true :=
  row_decoded_column integerGrams directData pair2085 pair1311 1311 pair_query1311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1311 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085
    pair1311 47 64 23 46 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2085.permutations pair_query1311.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2085 pair1311 2085 1311 3 2 10 8 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2085 pair_query1311 holo_map003
    holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 46 64 51 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3172 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 46
    23 64 48 2 20 8 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3195 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 46 47 48 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query4311 ordered_query3129 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 46 23 47 51 2 26 1 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4334 ordered_query1588 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_01)

theorem coefficient_2085_1590 :
    rowColumnCheck integerGrams directData pair2085 1590 = true :=
  row_decoded_column integerGrams directData pair2085 pair1590 1590 pair_query1590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair1590 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2085 pair1590 47 64 30 45 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2085.permutations
    pair_query1590.permutations (row_hnum_of_cached_queries integerGrams directData pair2085 pair1590 2085 1590 3 2 10 9 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2085
    pair_query1590 holo_map003 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 45 64 49 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3179 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 45 30 64 50 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3194 ordered_query2074 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 30 45 47 50 2 18 25 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4318 ordered_query3062 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 45 30 47 49 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4333 ordered_query2057
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_2085_2085 :
    rowColumnCheck integerGrams directData pair2085 2085 = true :=
  row_decoded_column integerGrams directData pair2085 pair2085 2085 pair_query2085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair2085 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2085 pair2085 47 64 47 64 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2085.permutations
    pair_query2085.permutations (row_hnum_of_cached_queries integerGrams directData pair2085 pair2085 2085 2085 3 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2085
    pair_query2085 holo_map003 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 64 64 0 0 47 64 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3213 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 64 47 64 3 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3213 ordered_query3213 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 47 64 47 3 2 25 25 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4335 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 47 47 0 0 64 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4352 ordered_query3196
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4335 (by decide +kernel) )) scalar047_03)

theorem coefficient_2085_2190 :
    rowColumnCheck integerGrams directData pair2085 2190 = true :=
  row_decoded_column integerGrams directData pair2085 pair2190 2190 pair_query2190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair2190 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2085 pair2190 47 64 54 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2085.permutations
    pair_query2190.permutations (row_hnum_of_cached_queries integerGrams directData pair2085 pair2190 2085 2190 3 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query2085
    pair_query2190 holo_map003 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 57 64 2 1 8 9 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query3203 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 57 54 64 1 1 20 27 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3682 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 57 47 1 1 37 30 40 1 1 (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4342 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 57 54 47 2 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4345 ordered_query3665
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2085_2211 :
    rowColumnCheck integerGrams directData pair2085 2211 = true :=
  row_decoded_column integerGrams directData pair2085 pair2211 2211 pair_query2211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair2211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair2211 47 64 55 66 0 0 0 0 0 pair_query2085.permutations pair_query2211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair2211 2085 2211 3 2 10 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query2211 holo_map003 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    55 66 64 34 1 8 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3204 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 66 55 64 33 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3215 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 55 66 47 33 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4343 ordered_query4469
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 55 47 34 1 29 18 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4354 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2085_2221 :
    rowColumnCheck integerGrams directData pair2085 2221 = true :=
  row_decoded_column integerGrams directData pair2085 pair2221 2221 pair_query2221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2085 pair2221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2085 pair2221 47 64 56 65 0 0 0 0 0 pair_query2085.permutations pair_query2221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2085 pair2221 2085 2221 3 2 10 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2085 pair_query2221 holo_map003 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    56 65 64 32 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 65 56 64 35 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3214 ordered_query3816 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 56 65 47 35 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4344 ordered_query4402
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 56 47 32 1 39 18 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_0045 :
    rowColumnCheck integerGrams directData pair2086 45 = true :=
  row_decoded_column integerGrams directData pair2086 pair0045 45 pair_query0045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair0045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair0045 47 65 0 45 0 0 0 0 0 pair_query2086.permutations pair_query0045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair0045 2086 45 35 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query0045 holo_map035 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0
    45 65 17 1 10 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 0 65 50 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query0065 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 45 47 50 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4355 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 0 47 17 1 38 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4400 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_0982 :
    rowColumnCheck integerGrams directData pair2086 982 = true :=
  row_decoded_column integerGrams directData pair2086 pair0982 982 pair_query0982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair0982 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2086 pair0982 47 65 16 46 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2086.permutations
    pair_query0982.permutations (row_hnum_of_cached_queries integerGrams directData pair2086 pair0982 2086 982 35 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2086
    pair_query0982 holo_map035 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 46 65 19 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3165 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 46 16 65 48 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3195 ordered_query1137 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 46 47 48 2 18 25 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4371 ordered_query3129 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 46 16 47 19 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4401 ordered_query1119
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_00)

theorem coefficient_2086_1302 :
    rowColumnCheck integerGrams directData pair2086 1302 = true :=
  row_decoded_column integerGrams directData pair2086 pair1302 1302 pair_query1302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1302 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1302 47 65 23 37 0 0 0 0 0 pair_query2086.permutations pair_query1302.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1302 2086 1302 35 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1302 holo_map035 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    23 37 65 51 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3172 ordered_query2544 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 37 23 65 16 1 20 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0808 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 37 47 16 1 18 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4378 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 23 47 51 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4392 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1346 :
    rowColumnCheck integerGrams directData pair2086 1346 = true :=
  row_decoded_column integerGrams directData pair2086 pair1346 1346 pair_query1346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1346 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1346 47 65 24 38 0 0 0 0 0 pair_query2086.permutations pair_query1346.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1346 2086 1346 35 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1346 holo_map035 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    24 38 65 59 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3173 ordered_query2611 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 24 65 24 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24 38 47 24 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4379 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 38 24 47 59 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4393 ordered_query1655 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1389 :
    rowColumnCheck integerGrams directData pair2086 1389 = true :=
  row_decoded_column integerGrams directData pair2086 pair1389 1389 pair_query1389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1389 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1389 47 65 25 39 0 0 0 0 0 pair_query2086.permutations pair_query1389.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1389 2086 1389 35 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1389 holo_map035 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    25 39 65 187 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3174 ordered_query2678 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 25 65 152 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 39 47 152 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4380 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 39 25 47 187 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4394 ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1431 :
    rowColumnCheck integerGrams directData pair2086 1431 = true :=
  row_decoded_column integerGrams directData pair2086 pair1431 1431 pair_query1431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1431 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1431 47 65 26 40 0 0 0 0 0 pair_query2086.permutations pair_query1431.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1431 2086 1431 35 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1431 holo_map035 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    26 40 65 179 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3175 ordered_query2745 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 26 65 144 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 40 47 144 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4381 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 40 26 47 179 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4395 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1472 :
    rowColumnCheck integerGrams directData pair2086 1472 = true :=
  row_decoded_column integerGrams directData pair2086 pair1472 1472 pair_query1472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1472 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1472 47 65 27 41 0 0 0 0 0 pair_query2086.permutations pair_query1472.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1472 2086 1472 35 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1472 holo_map035 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    27 41 65 55 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 27 65 20 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 41 47 20 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4382 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 41 27 47 55 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4396 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1512 :
    rowColumnCheck integerGrams directData pair2086 1512 = true :=
  row_decoded_column integerGrams directData pair2086 pair1512 1512 pair_query1512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1512 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1512 47 65 28 42 0 0 0 0 0 pair_query2086.permutations pair_query1512.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1512 2086 1512 35 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1512 holo_map035 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    28 42 65 119 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query2879 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 28 65 84 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 42 47 84 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4383 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 42 28 47 119 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4397 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1551 :
    rowColumnCheck integerGrams directData pair2086 1551 = true :=
  row_decoded_column integerGrams directData pair2086 pair1551 1551 pair_query1551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1551 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair1551 47 65 29 43 0 0 0 0 0 pair_query2086.permutations pair_query1551.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair1551 2086 1551 35 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1551 holo_map035 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    29 43 65 115 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query2946 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 29 65 80 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 29 43 47 80 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4384 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 43 29 47 115 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4398 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_1589 :
    rowColumnCheck integerGrams directData pair2086 1589 = true :=
  row_decoded_column integerGrams directData pair2086 pair1589 1589 pair_query1589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1589 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086
    pair1589 47 65 30 44 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2086.permutations pair_query1589.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2086 pair1589 2086 1589 35 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1589 holo_map035
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 44 65 49 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3179 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 44
    30 65 18 2 20 9 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3193 ordered_query2075 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 44 47 18 2 18 25 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query4385 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 44 30 47 49 2 26 1 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4399 ordered_query2057 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_01)

theorem coefficient_2086_2086 :
    rowColumnCheck integerGrams directData pair2086 2086 = true :=
  row_decoded_column integerGrams directData pair2086 pair2086 2086 pair_query2086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2086 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2086 pair2086 47 65 47 65 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2086.permutations
    pair_query2086.permutations (row_hnum_of_cached_queries integerGrams directData pair2086 pair2086 2086 2086 35 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2086
    pair_query2086 holo_map035 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 65 65 0 0 47 65 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3214 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 65 47 65 35 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3214 ordered_query3214 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 47 65 47 35 2 25 25 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4402 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 47 47 0 0 65 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4420 ordered_query3196
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4402 (by decide +kernel) )) scalar047_03)

theorem coefficient_2086_2199 :
    rowColumnCheck integerGrams directData pair2086 2199 = true :=
  row_decoded_column integerGrams directData pair2086 pair2199 2199 pair_query2199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair2199 47 65 54 66 0 0 0 0 0 pair_query2086.permutations pair_query2199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair2199 2086 2199 35 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query2199 holo_map035 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 54 66 65 2 1 8 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3203 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 66 54 65 33 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3215 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 54 66 47 33 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4409 ordered_query4469
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 54 47 2 1 29 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2086_2202 :
    rowColumnCheck integerGrams directData pair2086 2202 = true :=
  row_decoded_column integerGrams directData pair2086 pair2202 2202 pair_query2202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2202 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2086 pair2202 47 65 55 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2086.permutations
    pair_query2202.permutations (row_hnum_of_cached_queries integerGrams directData pair2086 pair2202 2086 2202 35 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2086 pair_query2202 holo_map035 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 57 65 34 1 8 9 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3204 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 57 55 65 1 1 20 28 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3750
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 57 47 1 1 38 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4410 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 55 47 34 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4412
    ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2086_2220 :
    rowColumnCheck integerGrams directData pair2086 2220 = true :=
  row_decoded_column integerGrams directData pair2086 pair2220 2220 pair_query2220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2086 pair2220 47 65 56 64 0 0 0 0 0 pair_query2086.permutations pair_query2220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2086 pair2220 2086 2220 35 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2086 pair_query2220 holo_map035 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 56 64 65 32 1 8 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 56 65 3 2 20 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3213 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 56 64 47 3 2 26 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4411 ordered_query4335
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 56 47 32 1 29 18 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_0046 :
    rowColumnCheck integerGrams directData pair2087 46 = true :=
  row_decoded_column integerGrams directData pair2087 pair0046 46 pair_query0046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair0046 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair0046 47 66 0 46 0 0 0 0 0 pair_query2087.permutations pair_query0046.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair0046 2087 46 33 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query0046 holo_map033 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0
    46 66 17 1 10 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 46 0 66 48 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query0066 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 46 47 48 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4422 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 0 47 17 1 39 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4468 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1560 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_0981 :
    rowColumnCheck integerGrams directData pair2087 981 = true :=
  row_decoded_column integerGrams directData pair2087 pair0981 981 pair_query0981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair0981 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087
    pair0981 47 66 16 45 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2087.permutations pair_query0981.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2087 pair0981 2087 981 33 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2087 pair_query0981 holo_map033
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 45 66 19 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3165 ordered_query3081 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 45
    16 66 50 2 20 8 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1138 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 16 45 47 50 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query4438 ordered_query3062 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 45 16 47 19 2 27 1 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4467 ordered_query1119 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_01)

theorem coefficient_2087_1309 :
    rowColumnCheck integerGrams directData pair2087 1309 = true :=
  row_decoded_column integerGrams directData pair2087 pair1309 1309 pair_query1309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1309 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2087 pair1309 47 66 23 44 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2087.permutations
    pair_query1309.permutations (row_hnum_of_cached_queries integerGrams directData pair2087 pair1309 2087 1309 33 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2087
    pair_query1309 holo_map033 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 44 66 51 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3172 ordered_query3014 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 44 23 66 18 2 20 8 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3193 ordered_query1607 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 23 44 47 18 2 19 25 28 1 (-1) 34242231940427512342629963675
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4445 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 44 23 47 51 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4466 ordered_query1588
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_2087_1582 :
    rowColumnCheck integerGrams directData pair2087 1582 = true :=
  row_decoded_column integerGrams directData pair2087 pair1582 1582 pair_query1582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1582 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1582 47 66 30 37 0 0 0 0 0 pair_query2087.permutations pair_query1582.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1582 2087 1582 33 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1582 holo_map033 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    30 37 66 49 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3179 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 37 30 66 16 1 20 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0809 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 37 47 16 1 19 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4452 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0790 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 30 47 49 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4459 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_1619 :
    rowColumnCheck integerGrams directData pair2087 1619 = true :=
  row_decoded_column integerGrams directData pair2087 pair1619 1619 pair_query1619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1619 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1619 47 66 31 38 0 0 0 0 0 pair_query2087.permutations pair_query1619.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1619 2087 1619 33 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1619 holo_map033 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    31 38 66 57 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3180 ordered_query2612 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 31 66 24 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query2143 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31 38 47 24 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4453 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 38 31 47 57 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4460 ordered_query2124 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_1655 :
    rowColumnCheck integerGrams directData pair2087 1655 = true :=
  row_decoded_column integerGrams directData pair2087 pair1655 1655 pair_query1655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1655 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1655 47 66 32 39 0 0 0 0 0 pair_query2087.permutations pair_query1655.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1655 2087 1655 33 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1655 holo_map033 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    32 39 66 185 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3181 ordered_query2679 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 39 32 66 152 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 39 47 152 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4454 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 39 32 47 185 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4461 ordered_query2191 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_1690 :
    rowColumnCheck integerGrams directData pair2087 1690 = true :=
  row_decoded_column integerGrams directData pair2087 pair1690 1690 pair_query1690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1690 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1690 47 66 33 40 0 0 0 0 0 pair_query2087.permutations pair_query1690.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1690 2087 1690 33 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1690 holo_map033 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    33 40 66 177 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3182 ordered_query2746 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 40 33 66 144 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 40 47 144 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4455 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 40 33 47 177 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4462 ordered_query2258 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_1724 :
    rowColumnCheck integerGrams directData pair2087 1724 = true :=
  row_decoded_column integerGrams directData pair2087 pair1724 1724 pair_query1724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1724 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1724 47 66 34 41 0 0 0 0 0 pair_query2087.permutations pair_query1724.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1724 2087 1724 33 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1724 holo_map033 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    34 41 66 53 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query2813 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 34 66 20 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query2344 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34 41 47 20 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4456 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 41 34 47 53 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4463 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_1757 :
    rowColumnCheck integerGrams directData pair2087 1757 = true :=
  row_decoded_column integerGrams directData pair2087 pair1757 1757 pair_query1757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1757 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1757 47 66 35 42 0 0 0 0 0 pair_query2087.permutations pair_query1757.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1757 2087 1757 33 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1757 holo_map033 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    35 42 66 117 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query2880 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 42 35 66 84 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query2411 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35 42 47 84 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4457 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 42 35 47 117 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4464 ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_1789 :
    rowColumnCheck integerGrams directData pair2087 1789 = true :=
  row_decoded_column integerGrams directData pair2087 pair1789 1789 pair_query1789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1789 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair1789 47 66 36 43 0 0 0 0 0 pair_query2087.permutations pair_query1789.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair1789 2087 1789 33 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1789 holo_map033 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    36 43 66 113 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query2947 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 43 36 66 80 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query2478 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 36 43 47 80 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4458 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 43 36 47 113 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4465 ordered_query2459 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_2087 :
    rowColumnCheck integerGrams directData pair2087 2087 = true :=
  row_decoded_column integerGrams directData pair2087 pair2087 2087 pair_query2087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair2087 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2087 pair2087 47 66 47 66 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2087.permutations
    pair_query2087.permutations (row_hnum_of_cached_queries integerGrams directData pair2087 pair2087 2087 2087 33 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2087
    pair_query2087 holo_map033 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 66 66 0 0 47 66 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3215 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 66 47 66 33 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3215 ordered_query3215 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 66 47 33 2 25 25 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4469 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 47 47 0 0 66 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4488 ordered_query3196
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4469 (by decide +kernel) )) scalar047_03)

theorem coefficient_2087_2198 :
    rowColumnCheck integerGrams directData pair2087 2198 = true :=
  row_decoded_column integerGrams directData pair2087 pair2198 2198 pair_query2198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair2198 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair2198 47 66 54 65 0 0 0 0 0 pair_query2087.permutations pair_query2198.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair2198 2087 2198 33 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query2198 holo_map033 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 54 65 66 2 1 8 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3203 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 65 54 66 35 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3214 ordered_query3684 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 54 65 47 35 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4476 ordered_query4402
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 65 54 47 2 1 39 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4487 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_2209 :
    rowColumnCheck integerGrams directData pair2087 2209 = true :=
  row_decoded_column integerGrams directData pair2087 pair2209 2209 pair_query2209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair2209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2087 pair2209 47 66 55 64 0 0 0 0 0 pair_query2087.permutations pair_query2209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2087 pair2209 2087 2209 33 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2087 pair_query2209 holo_map033 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 55 64 66 34 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3204 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 55 66 3 2 20 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3213 ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 55 64 47 3 2 27 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4477 ordered_query4335
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 55 47 34 1 39 18 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4486 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2087_2213 :
    rowColumnCheck integerGrams directData pair2087 2213 = true :=
  row_decoded_column integerGrams directData pair2087 pair2213 2213 pair_query2213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair2213 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2087 pair2213 47 66 56 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2087.permutations
    pair_query2213.permutations (row_hnum_of_cached_queries integerGrams directData pair2087 pair2213 2087 2213 33 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2087 pair_query2213 holo_map033 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 57 66 32 1 8 9 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3205 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 57 56 66 1 1 20 29 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3818
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0829 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 57 47 1 1 39 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4478 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 57 56 47 32 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4479
    ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
