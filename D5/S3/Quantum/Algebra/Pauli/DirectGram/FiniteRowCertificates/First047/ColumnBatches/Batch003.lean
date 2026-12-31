/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch003.coefficient_2077_2003
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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

theorem coefficient_2077_2003 :
    rowColumnCheck integerGrams directData pair2077 2003 = true :=
  row_decoded_column integerGrams directData pair2077 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair2003 47 56 44 45 0 0 0 0 0 pair_query2077.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair2003 2077 2003 32 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 44 45 56 18 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query3071 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 45 44 56 50 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query3004 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 44 45 47 50 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3796 ordered_query3062 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 45
    44 47 18 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3797 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2077_2077 :
    rowColumnCheck integerGrams directData pair2077 2077 = true :=
  row_decoded_column integerGrams directData pair2077 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair2077 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2077 pair2077 47 56 47 56 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2077.permutations
    pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData pair2077 pair2077 2077 2077 32 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2077
    pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 56 56 0 0 47 56 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3205 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 56 47 56 32 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3205 ordered_query3205 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 56 47 32 1 18 18 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3799 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 47 47 0 0 56 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3808 ordered_query3196
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3799 (by decide +kernel) )) scalar057_06)

theorem coefficient_2077_2188 :
    rowColumnCheck integerGrams directData pair2077 2188 = true :=
  row_decoded_column integerGrams directData pair2077 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair2188 47 56 54 55 0 0 0 0 0 pair_query2077.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair2188 2077 2188 32 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 54 55 56 2 1 8 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3203 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 55 54 56 34 1 8 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3204 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 55 47 34 1 38 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query3732
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 54 47 2 1 38 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3807 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_2232 :
    rowColumnCheck integerGrams directData pair2077 2232 = true :=
  row_decoded_column integerGrams directData pair2077 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair2232 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2077 pair2232 47 56 57 66 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2077.permutations
    pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData pair2077 pair2232 2077 2232 32 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2077
    pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 66 56 1 1 20 39 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 66 57 56 33 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3215 ordered_query3875 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 57 66 47 33 2 21 25 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3809 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 66 57 47 1 1 29 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3818 ordered_query3866
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_2077_2273 :
    rowColumnCheck integerGrams directData pair2077 2273 = true :=
  row_decoded_column integerGrams directData pair2077 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair2273 47 56 64 65 0 0 0 0 0 pair_query2077.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair2273 2077 2273 32 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 64 65 56 3 2 20 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3213 ordered_query4411 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 65 64 56 35 2 20 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3214 ordered_query4344 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 64 65 47 35 2 23 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3816 ordered_query4402
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 65 64 47 3 2 23 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3817 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0037 :
    rowColumnCheck integerGrams directData pair2078 37 = true :=
  row_decoded_column integerGrams directData pair2078 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0037 47 57 0 37 0 0 0 0 0 pair_query2078.permutations pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0037 2078 37 1 1 10 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 37
    57 17 1 10 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0420 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 0 57 16 1 20 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0800 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 37 47 16 1 10 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3819 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 0 47 17 1 30 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3856 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1200 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0104 :
    rowColumnCheck integerGrams directData pair2078 104 = true :=
  row_decoded_column integerGrams directData pair2078 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0104 47 57 1 38 0 0 0 0 0 pair_query2078.permutations pair_query0104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0104 2078 104 1 1 10 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0104 holo_map001 holo_dim1 holo_nums1 entry_holo1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1
    38 57 25 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3150 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 1 57 24 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 38 47 24 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3820 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 1 47 25 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3857 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0170 :
    rowColumnCheck integerGrams directData pair2078 170 = true :=
  row_decoded_column integerGrams directData pair2078 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0170 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0170 47 57 2 39 0 0 0 0 0 pair_query2078.permutations pair_query0170.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0170 2078 170 1 1 10 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0170 holo_map001 holo_dim1 holo_nums1 entry_holo1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2
    39 57 153 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3151 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 2 57 152 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 39 47 152 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3821 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 2 47 153 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3858 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0235 :
    rowColumnCheck integerGrams directData pair2078 235 = true :=
  row_decoded_column integerGrams directData pair2078 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0235 47 57 3 40 0 0 0 0 0 pair_query2078.permutations pair_query0235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0235 2078 235 1 1 10 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0235 holo_map001 holo_dim1 holo_nums1 entry_holo1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3
    40 57 145 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3152 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 3 57 144 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 40 47 144 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3822 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 3 47 145 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3859 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0299 :
    rowColumnCheck integerGrams directData pair2078 299 = true :=
  row_decoded_column integerGrams directData pair2078 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0299 47 57 4 41 0 0 0 0 0 pair_query2078.permutations pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0299 2078 299 1 1 10 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4
    41 57 21 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 4 57 20 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 41 47 20 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3823 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 4 47 21 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3860 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0542 :
    rowColumnCheck integerGrams directData pair2078 542 = true :=
  row_decoded_column integerGrams directData pair2078 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0542 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0542 47 57 8 42 0 0 0 0 0 pair_query2078.permutations pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0542 2078 542 1 1 10 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8
    42 57 85 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 8 57 84 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 42 47 84 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3827 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 8 47 85 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3861 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0769 :
    rowColumnCheck integerGrams directData pair2078 769 = true :=
  row_decoded_column integerGrams directData pair2078 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0769 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0769 47 57 12 43 0 0 0 0 0 pair_query2078.permutations pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0769 2078 769 1 1 10 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12
    43 57 81 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 12 57 80 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 43 47 80 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3831 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 12 47 81 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3862 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_0980 :
    rowColumnCheck integerGrams directData pair2078 980 = true :=
  row_decoded_column integerGrams directData pair2078 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair0980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair0980 47 57 16 44 0 0 0 0 0 pair_query2078.permutations pair_query0980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair0980 2078 980 1 1 10 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query0980 holo_map001 holo_dim1 holo_nums1 entry_holo1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16
    44 57 19 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3165 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 16 57 18 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 16 44 47 18 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3835 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 16 47 19 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3863 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_1310 :
    rowColumnCheck integerGrams directData pair2078 1310 = true :=
  row_decoded_column integerGrams directData pair2078 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair1310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair1310 47 57 23 45 0 0 0 0 0 pair_query2078.permutations pair_query1310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair1310 2078 1310 1 1 10 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query1310 holo_map001 holo_dim1 holo_nums1 entry_holo1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23
    45 57 51 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3172 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 23 57 50 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1598 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 23 45 47 50 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3842 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45 23 47 51 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3864 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_1591 :
    rowColumnCheck integerGrams directData pair2078 1591 = true :=
  row_decoded_column integerGrams directData pair2078 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair1591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078 pair1591 47 57 30 46 0 0 0 0 0 pair_query2078.permutations pair_query1591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2078 pair1591 2078 1591 1 1 10 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query1591 holo_map001 holo_dim1 holo_nums1 entry_holo1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30
    46 57 49 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3179 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 46 30 57 48 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2067 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 30 46 47 48 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3849 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 30 47 49 2 24 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3865 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_2078_2078 :
    rowColumnCheck integerGrams directData pair2078 2078 = true :=
  row_decoded_column integerGrams directData pair2078 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2078 23865452385123749400000000000 16 4 (34602567905933968974342489180 +
    (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2078
    pair2078 47 57 47 57 34602567905933968974342489180 38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080 pair_query2078.permutations pair_query2078.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2078 pair2078 2078 2078 1 1 10 10 20 1 1 34602567905933968974342489180 34602567905933968974342489180 _ _ IntegerQuarticData.holo1 pair_query2078 pair_query2078 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 57 57 0 0 47 57 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
    ordered_query3196 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57
    47 57 1 1 20 20 40 1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query3206 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0820 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 57 47 1 1 30 30 40 1 1 87506126367007252498544280330 87506126367007252498544280330
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 57 47 47 0 0 57 47 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0 ordered_query3876 ordered_query3196 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3866 (by decide +kernel) )) scalar047_04)

theorem coefficient_2078_2098 :
    rowColumnCheck integerGrams directData pair2078 2098 = true :=
  row_decoded_column integerGrams directData pair2078 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2098 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2098 47 57 48 58 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2098 2078 2098 1 1 10 11 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 58 57 8 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3197 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    58 48 57 9 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3207 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 58 47 9 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3867
    ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 48 47 8 1 9 18 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3877 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2117 :
    rowColumnCheck integerGrams directData pair2078 2117 = true :=
  row_decoded_column integerGrams directData pair2078 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2117 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2117 47 57 49 59 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2117 2078 2117 1 1 10 12 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 59 57 136 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3198 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    59 49 57 137 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3208 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 59 47 137 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3868
    ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 49 47 136 1 9 18 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3878 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2135 :
    rowColumnCheck integerGrams directData pair2078 2135 = true :=
  row_decoded_column integerGrams directData pair2078 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2135 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2135 47 57 50 60 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2135 2078 2135 1 1 10 13 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 60 57 128 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3199 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    60 50 57 129 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3209 ordered_query3407 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 50 60 47 129 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3869
    ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 50 47 128 1 9 18 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3879 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2152 :
    rowColumnCheck integerGrams directData pair2078 2152 = true :=
  row_decoded_column integerGrams directData pair2078 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2152 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2152 47 57 51 61 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2152 2078 2152 1 1 10 14 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 61 57 4 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3200 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    61 51 57 5 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3210 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 61 47 5 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3870
    ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 51 47 4 1 9 18 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3880 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2168 :
    rowColumnCheck integerGrams directData pair2078 2168 = true :=
  row_decoded_column integerGrams directData pair2078 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2168 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2168 47 57 52 62 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2168 2078 2168 1 1 10 15 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 62 57 68 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3201 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    62 52 57 69 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3211 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 62 47 69 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3871
    ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 52 47 68 1 9 18 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3881 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2183 :
    rowColumnCheck integerGrams directData pair2078 2183 = true :=
  row_decoded_column integerGrams directData pair2078 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2183 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2183 47 57 53 63 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2183 2078 2183 1 1 10 16 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 63 57 64 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3202 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    63 53 57 65 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3212 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 63 47 65 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3872
    ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 53 47 64 1 9 18 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3882 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2197 :
    rowColumnCheck integerGrams directData pair2078 2197 = true :=
  row_decoded_column integerGrams directData pair2078 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2197 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2197 47 57 54 64 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2197 2078 2197 1 1 10 17 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 64 57 2 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3203 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 64 54 57 3 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3213 ordered_query3675 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 54 64 47 3 2 24 25 28 1 1 (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3873 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 64 54 47 2 1 9 18 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3883 ordered_query3665
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378 (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2210 :
    rowColumnCheck integerGrams directData pair2078 2210 = true :=
  row_decoded_column integerGrams directData pair2078 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2210 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2210 47 57 55 65 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2210 2078 2210 1 1 10 18 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 65 57 34 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3204 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 65 55 57 35 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3214 ordered_query3742 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 55 65 47 35 2 24 25 28 1 1 (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3874 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 65 55 47 34 1 9 18 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3884 ordered_query3732
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378 (by decide +kernel) )) scalar065_11)

theorem coefficient_2078_2222 :
    rowColumnCheck integerGrams directData pair2078 2222 = true :=
  row_decoded_column integerGrams directData pair2078 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2078 pair2222 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2078 pair2222 47 57 56 66 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2078.permutations
    pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData pair2078 pair2222 2078 2222 1 1 10 19 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2078
    pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 66 57 32 1 8 19 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3205 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0339 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 66 56 57 33 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3215 ordered_query3809 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 56 66 47 33 2 24 25 28 1 1 (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3875 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 56 47 32 1 9 18 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3885 ordered_query3799
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0378 (by decide +kernel) )) scalar065_11)

theorem coefficient_2079_0038 :
    rowColumnCheck integerGrams directData pair2079 38 = true :=
  row_decoded_column integerGrams directData pair2079 pair0038 38 pair_query0038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0038 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair0038 47 58 0 38 0 0 0 0 0 pair_query2079.permutations pair_query0038.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair0038 2079 38 9 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0038 holo_map009 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 38
    58 17 1 10 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0421 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 0 58 24 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query0058 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 38 47 24 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3886 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 0 47 17 1 31 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3924 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_0103 :
    rowColumnCheck integerGrams directData pair2079 103 = true :=
  row_decoded_column integerGrams directData pair2079 pair0103 103 pair_query0103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair0103 47 58 1 37 0 0 0 0 0 pair_query2079.permutations pair_query0103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair0103 2079 103 9 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0103 holo_map009 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1
    37 58 25 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3150 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 1 58 16 1 20 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 37 47 16 1 11 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3887 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 1 47 25 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3923 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_0171 :
    rowColumnCheck integerGrams directData pair2079 171 = true :=
  row_decoded_column integerGrams directData pair2079 pair0171 171 pair_query0171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0171 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079
    pair0171 47 58 2 40 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2079.permutations pair_query0171.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2079 pair0171 2079 171 9 2 10 8 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0171 holo_map009
    holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 40 58 153 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 2 58 144 2 20 8 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3189 ordered_query0192 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2 40 47 144 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3888
    ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 2 47 153 2 26 1 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3926 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) )) scalar047_01)

theorem coefficient_2079_0234 :
    rowColumnCheck integerGrams directData pair2079 234 = true :=
  row_decoded_column integerGrams directData pair2079 pair0234 234 pair_query0234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0234 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2079 pair0234 47 58 3 39 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2079.permutations
    pair_query0234.permutations (row_hnum_of_cached_queries integerGrams directData pair2079 pair0234 2079 234 9 2 10 9 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2079
    pair_query0234 holo_map009 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 39 58 145 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3152 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    39 3 58 152 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3188 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 39 47 152 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3889 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 39 3 47 145 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3925 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_2079_0361 :
    rowColumnCheck integerGrams directData pair2079 361 = true :=
  row_decoded_column integerGrams directData pair2079 pair0361 361 pair_query0361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0361 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair0361 47 58 5 41 0 0 0 0 0 pair_query2079.permutations pair_query0361.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair0361 2079 361 9 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0361 holo_map009 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 5
    41 58 29 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3154 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 5 58 20 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 41 47 20 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3891 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 5 47 29 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3927 ordered_query0382 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_0600 :
    rowColumnCheck integerGrams directData pair2079 600 = true :=
  row_decoded_column integerGrams directData pair2079 pair0600 600 pair_query0600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0600 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair0600 47 58 9 42 0 0 0 0 0 pair_query2079.permutations pair_query0600.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair0600 2079 600 9 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0600 holo_map009 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9
    42 58 93 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 9 58 84 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 42 47 84 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3895 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 9 47 93 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3928 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_0823 :
    rowColumnCheck integerGrams directData pair2079 823 = true :=
  row_decoded_column integerGrams directData pair2079 pair0823 823 pair_query0823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair0823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair0823 47 58 13 43 0 0 0 0 0 pair_query2079.permutations pair_query0823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair0823 2079 823 9 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query0823 holo_map009 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13
    43 58 89 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 13 58 80 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 43 47 80 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3899 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 13 47 89 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3929 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_1030 :
    rowColumnCheck integerGrams directData pair2079 1030 = true :=
  row_decoded_column integerGrams directData pair2079 pair1030 1030 pair_query1030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair1030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair1030 47 58 17 44 0 0 0 0 0 pair_query2079.permutations pair_query1030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair1030 2079 1030 9 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query1030 holo_map009 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 17
    44 58 27 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3166 ordered_query3006 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 17 58 18 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 44 47 18 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3903 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 44 17 47 27 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3930 ordered_query1186 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_1353 :
    rowColumnCheck integerGrams directData pair2079 1353 = true :=
  row_decoded_column integerGrams directData pair2079 pair1353 1353 pair_query1353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair1353 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair1353 47 58 24 45 0 0 0 0 0 pair_query2079.permutations pair_query1353.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair1353 2079 1353 9 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query1353 holo_map009 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 24
    45 58 59 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3173 ordered_query3073 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 24 58 50 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1666 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 24 45 47 50 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3910 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 45 24 47 59 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3931 ordered_query1655 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_1627 :
    rowColumnCheck integerGrams directData pair2079 1627 = true :=
  row_decoded_column integerGrams directData pair2079 pair1627 1627 pair_query1627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair1627 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair1627 47 58 31 46 0 0 0 0 0 pair_query2079.permutations pair_query1627.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair1627 2079 1627 9 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query1627 holo_map009 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 31
    46 58 57 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3180 ordered_query3140 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 46 31 58 48 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2135 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 46 47 48 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3917 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 46 31 47 57 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3932 ordered_query2124 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_2079 :
    rowColumnCheck integerGrams directData pair2079 2079 = true :=
  row_decoded_column integerGrams directData pair2079 pair2079 2079 pair_query2079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair2079 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2079 pair2079 47 58 47 58 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2079.permutations
    pair_query2079.permutations (row_hnum_of_cached_queries integerGrams directData pair2079 pair2079 2079 2079 9 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2079
    pair_query2079 holo_map009 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 58 58 0 0 47 58 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3207 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 58 47 58 9 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3207 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 58 47 9 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3933 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    58 47 47 0 0 58 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3944 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3933 (by decide +kernel) )) scalar047_03)

theorem coefficient_2079_2097 :
    rowColumnCheck integerGrams directData pair2079 2097 = true :=
  row_decoded_column integerGrams directData pair2079 pair2097 2097 pair_query2097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair2097 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2079 pair2097 47 58 48 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2079.permutations
    pair_query2097.permutations (row_hnum_of_cached_queries integerGrams directData pair2079 pair2097 2079 2097 9 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query2079
    pair_query2097 holo_map009 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 57 58 8 1 8 9 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query3197 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    57 48 58 1 1 20 21 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0821 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 57 47 1 1 31 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query3934 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 57 48 47 8 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3943 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2079_2118 :
    rowColumnCheck integerGrams directData pair2079 2118 = true :=
  row_decoded_column integerGrams directData pair2079 pair2118 2118 pair_query2118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair2118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair2118 47 58 49 60 0 0 0 0 0 pair_query2079.permutations pair_query2118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair2118 2079 2118 9 2 10 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query2118 holo_map009 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    49 60 58 136 1 8 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 60 49 58 129 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3209 ordered_query3341 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 49 60 47 129 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3935 ordered_query4067 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 49 47 136 1 29 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query3946 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2079_2134 :
    rowColumnCheck integerGrams directData pair2079 2134 = true :=
  row_decoded_column integerGrams directData pair2079 pair2134 2134 pair_query2134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2079 pair2134 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2079 pair2134 47 58 50 59 0 0 0 0 0 pair_query2079.permutations pair_query2134.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2079 pair2134 2079 2134 9 2 10 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2079 pair_query2134 holo_map009 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    50 59 58 128 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 59 50 58 137 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3208 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 50 59 47 137 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3936 ordered_query4000 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 50 47 128 1 39 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query3945 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_0039 :
    rowColumnCheck integerGrams directData pair2080 39 = true :=
  row_decoded_column integerGrams directData pair2080 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0039 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair0039 47 59 0 39 0 0 0 0 0 pair_query2080.permutations pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair0039 2080 39 137 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0
    39 59 17 1 10 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 0 59 152 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query0059 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 0 39 47 152 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3953 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 0 47 17 1 32 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3992 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_0106 :
    rowColumnCheck integerGrams directData pair2080 106 = true :=
  row_decoded_column integerGrams directData pair2080 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0106 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2080 pair0106 47 59 1 40 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2080.permutations
    pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData pair2080 pair0106 2080 106 137 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2080
    pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 40 59 25 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3150 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    40 1 59 144 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3189 ordered_query0126 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 1 40 47 144 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3954 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 40 1 47 25 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3993 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_00)

theorem coefficient_2080_0168 :
    rowColumnCheck integerGrams directData pair2080 168 = true :=
  row_decoded_column integerGrams directData pair2080 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair0168 47 59 2 37 0 0 0 0 0 pair_query2080.permutations pair_query0168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair0168 2080 168 137 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0168 holo_map137 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2
    37 59 153 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3151 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 2 59 16 1 20 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0802 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 37 47 16 1 12 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3955 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 2 47 153 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3990 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_0233 :
    rowColumnCheck integerGrams directData pair2080 233 = true :=
  row_decoded_column integerGrams directData pair2080 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0233 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080
    pair0233 47 59 3 38 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2080.permutations pair_query0233.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2080 pair0233 2080 233 137 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0233 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 38 59 145 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 38 3 59 24 2 20 9 28 (-1)
    1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3187 ordered_query0260 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 3 38 47 24 2 18 25 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3956
    ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 3 47 145 2 26 1 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3991 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) )) scalar047_01)

theorem coefficient_2080_0422 :
    rowColumnCheck integerGrams directData pair2080 422 = true :=
  row_decoded_column integerGrams directData pair2080 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0422 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair0422 47 59 6 41 0 0 0 0 0 pair_query2080.permutations pair_query0422.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair0422 2080 422 137 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0422 holo_map137 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6
    41 59 157 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 6 59 20 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 41 47 20 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3959 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 6 47 157 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3994 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_0657 :
    rowColumnCheck integerGrams directData pair2080 657 = true :=
  row_decoded_column integerGrams directData pair2080 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0657 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair0657 47 59 10 42 0 0 0 0 0 pair_query2080.permutations pair_query0657.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair0657 2080 657 137 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0657 holo_map137 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    10 42 59 221 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 10 59 84 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 42 47 84 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3963 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 10 47 221 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3995 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_0876 :
    rowColumnCheck integerGrams directData pair2080 876 = true :=
  row_decoded_column integerGrams directData pair2080 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair0876 47 59 14 43 0 0 0 0 0 pair_query2080.permutations pair_query0876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair0876 2080 876 137 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0876 holo_map137 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    14 43 59 217 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 14 59 80 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 43 47 80 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3967 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 14 47 217 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3996 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_1079 :
    rowColumnCheck integerGrams directData pair2080 1079 = true :=
  row_decoded_column integerGrams directData pair2080 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair1079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair1079 47 59 18 44 0 0 0 0 0 pair_query2080.permutations pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair1079 2080 1079 137 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    18 44 59 155 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3167 ordered_query3007 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 18 59 18 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1265 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 18 44 47 18 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3971 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 44 18 47 155 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3997 ordered_query1253 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_1395 :
    rowColumnCheck integerGrams directData pair2080 1395 = true :=
  row_decoded_column integerGrams directData pair2080 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair1395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair1395 47 59 25 45 0 0 0 0 0 pair_query2080.permutations pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair1395 2080 1395 137 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    25 45 59 187 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3174 ordered_query3074 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 25 59 50 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1734 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 25 45 47 50 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3978 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 45 25 47 187 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3998 ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_1662 :
    rowColumnCheck integerGrams directData pair2080 1662 = true :=
  row_decoded_column integerGrams directData pair2080 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair1662 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair1662 47 59 32 46 0 0 0 0 0 pair_query2080.permutations pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair1662 2080 1662 137 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    32 46 59 185 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3181 ordered_query3141 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 46 32 59 48 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2203 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 32 46 47 48 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3985 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 46 32 47 185 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3999 ordered_query2191 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_2080 :
    rowColumnCheck integerGrams directData pair2080 2080 = true :=
  row_decoded_column integerGrams directData pair2080 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2080 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2080 pair2080 47 59 47 59 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2080.permutations
    pair_query2080.permutations (row_hnum_of_cached_queries integerGrams directData pair2080 pair2080 2080 2080 137 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2080
    pair_query2080 holo_map137 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 59 59 0 0 47 59 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3208 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 59 47 59 137 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3208 ordered_query3208 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 47 59 47 137 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query4000 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    59 47 47 0 0 59 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4012 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4000 (by decide +kernel) )) scalar047_03)

theorem coefficient_2080_2100 :
    rowColumnCheck integerGrams directData pair2080 2100 = true :=
  row_decoded_column integerGrams directData pair2080 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair2100 47 59 48 60 0 0 0 0 0 pair_query2080.permutations pair_query2100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair2100 2080 2100 137 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query2100 holo_map137 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 48 60 59 8 1 8 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 60 48 59 129 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3209 ordered_query3275 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 48 60 47 129 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4001 ordered_query4067 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 48 47 8 1 29 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4013
    ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2080_2115 :
    rowColumnCheck integerGrams directData pair2080 2115 = true :=
  row_decoded_column integerGrams directData pair2080 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2115 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2080 pair2115 47 59 49 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2080.permutations
    pair_query2115.permutations (row_hnum_of_cached_queries integerGrams directData pair2080 pair2115 2080 2115 137 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2080 pair_query2115 holo_map137 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 57 59 136 1 8 9 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3198 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 57 49 59 1 1 20 22 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3342
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0822 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 57 47 1 1 32 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4002 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 49 47 136 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4010
    ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2080_2133 :
    rowColumnCheck integerGrams directData pair2080 2133 = true :=
  row_decoded_column integerGrams directData pair2080 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2133 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2080 pair2133 47 59 50 58 0 0 0 0 0 pair_query2080.permutations pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2080 pair2133 2080 2133 137 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2080 pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 50 58 59 128 1 8 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0359 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 58 50 59 9 2 20 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207 ordered_query3409 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 50 58 47 9 2 26 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4003 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 50 47 128 1 29 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4011 ordered_query3397
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1178 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_0040 :
    rowColumnCheck integerGrams directData pair2081 40 = true :=
  row_decoded_column integerGrams directData pair2081 pair0040 40 pair_query0040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair0040 47 60 0 40 0 0 0 0 0 pair_query2081.permutations pair_query0040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair0040 2081 40 129 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0040 holo_map129 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0
    40 60 17 1 10 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 0 60 144 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query0060 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 0 40 47 144 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4020 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 0 47 17 1 33 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4060 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_0105 :
    rowColumnCheck integerGrams directData pair2081 105 = true :=
  row_decoded_column integerGrams directData pair2081 pair0105 105 pair_query0105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0105 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081
    pair0105 47 60 1 39 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2081.permutations pair_query0105.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2081 pair0105 2081 105 129 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0105 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 39 60 25 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 1 60 152 2 20 8 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3188 ordered_query0127 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 1 39 47 152 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4021
    ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 1 47 25 2 27 1 28
    (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4059 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757
    (by decide +kernel) )) scalar047_01)

theorem coefficient_2081_0169 :
    rowColumnCheck integerGrams directData pair2081 169 = true :=
  row_decoded_column integerGrams directData pair2081 pair0169 169 pair_query0169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0169 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2081 pair0169 47 60 2 38 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2081.permutations
    pair_query0169.permutations (row_hnum_of_cached_queries integerGrams directData pair2081 pair0169 2081 169 129 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2081
    pair_query0169 holo_map129 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 38 60 153 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3151 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    38 2 60 24 2 20 8 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3187 ordered_query0194 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 2 38 47 24 2 19 25 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query4022 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 38 2 47 153 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4058 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_2081_0232 :
    rowColumnCheck integerGrams directData pair2081 232 = true :=
  row_decoded_column integerGrams directData pair2081 pair0232 232 pair_query0232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair0232 47 60 3 37 0 0 0 0 0 pair_query2081.permutations pair_query0232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair0232 2081 232 129 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0232 holo_map129 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3
    37 60 145 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3152 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 3 60 16 1 20 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0803 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 37 47 16 1 13 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4023 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 3 47 145 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4057 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_0482 :
    rowColumnCheck integerGrams directData pair2081 482 = true :=
  row_decoded_column integerGrams directData pair2081 pair0482 482 pair_query0482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0482 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair0482 47 60 7 41 0 0 0 0 0 pair_query2081.permutations pair_query0482.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair0482 2081 482 129 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0482 holo_map129 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7
    41 60 149 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 7 60 20 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 41 47 20 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4027 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 7 47 149 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4061 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_0713 :
    rowColumnCheck integerGrams directData pair2081 713 = true :=
  row_decoded_column integerGrams directData pair2081 pair0713 713 pair_query0713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0713 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair0713 47 60 11 42 0 0 0 0 0 pair_query2081.permutations pair_query0713.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair0713 2081 713 129 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0713 holo_map129 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    11 42 60 213 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 11 60 84 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 42 47 84 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4031 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 11 47 213 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4062 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_0928 :
    rowColumnCheck integerGrams directData pair2081 928 = true :=
  row_decoded_column integerGrams directData pair2081 pair0928 928 pair_query0928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair0928 47 60 15 43 0 0 0 0 0 pair_query2081.permutations pair_query0928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair0928 2081 928 129 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0928 holo_map129 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    15 43 60 209 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 15 60 80 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 43 47 80 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4035 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 15 47 209 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4063 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_1127 :
    rowColumnCheck integerGrams directData pair2081 1127 = true :=
  row_decoded_column integerGrams directData pair2081 pair1127 1127 pair_query1127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair1127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair1127 47 60 19 44 0 0 0 0 0 pair_query2081.permutations pair_query1127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair1127 2081 1127 129 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query1127 holo_map129 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    19 44 60 147 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3168 ordered_query3008 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 19 60 18 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1333 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 19 44 47 18 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4039 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 44 19 47 147 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4064 ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_1436 :
    rowColumnCheck integerGrams directData pair2081 1436 = true :=
  row_decoded_column integerGrams directData pair2081 pair1436 1436 pair_query1436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair1436 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair1436 47 60 26 45 0 0 0 0 0 pair_query2081.permutations pair_query1436.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair1436 2081 1436 129 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query1436 holo_map129 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    26 45 60 179 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3175 ordered_query3075 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 26 60 50 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1802 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 26 45 47 50 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4046 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 45 26 47 179 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4065 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_1696 :
    rowColumnCheck integerGrams directData pair2081 1696 = true :=
  row_decoded_column integerGrams directData pair2081 pair1696 1696 pair_query1696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair1696 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair1696 47 60 33 46 0 0 0 0 0 pair_query2081.permutations pair_query1696.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair1696 2081 1696 129 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query1696 holo_map129 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    33 46 60 177 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3182 ordered_query3142 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 46 33 60 48 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query2271 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 33 46 47 48 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4053 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 46 33 47 177 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4066 ordered_query2258 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_2081 :
    rowColumnCheck integerGrams directData pair2081 2081 = true :=
  row_decoded_column integerGrams directData pair2081 pair2081 2081 pair_query2081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2081 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2081 pair2081 47 60 47 60 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query2081.permutations
    pair_query2081.permutations (row_hnum_of_cached_queries integerGrams directData pair2081 pair2081 2081 2081 129 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2081
    pair_query2081 holo_map129 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 60 60 0 0 47 60 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3209 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 60 47 60 129 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3209 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 60 47 129 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query4067 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    60 47 47 0 0 60 47 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4080 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4067 (by decide +kernel) )) scalar047_03)

theorem coefficient_2081_2099 :
    rowColumnCheck integerGrams directData pair2081 2099 = true :=
  row_decoded_column integerGrams directData pair2081 pair2099 2099 pair_query2099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair2099 47 60 48 59 0 0 0 0 0 pair_query2081.permutations pair_query2099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair2099 2081 2099 129 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query2099 holo_map129 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 48 59 60 8 1 8 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 59 48 60 137 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3208 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 59 47 137 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4068 ordered_query4000 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 48 47 8 1 39 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079
    ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_2116 :
    rowColumnCheck integerGrams directData pair2081 2116 = true :=
  row_decoded_column integerGrams directData pair2081 pair2116 2116 pair_query2116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2081 pair2116 47 60 49 58 0 0 0 0 0 pair_query2081.permutations pair_query2116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2081 pair2116 2081 2116 129 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2081 pair_query2116 holo_map129 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 49 58 60 136 1 8 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 58 49 60 9 2 20 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 49 58 47 9 2 27 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4069 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 49 47 136 1 39 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4078 ordered_query3330
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1578 (by decide +kernel) )) scalar065_10)

theorem coefficient_2081_2132 :
    rowColumnCheck integerGrams directData pair2081 2132 = true :=
  row_decoded_column integerGrams directData pair2081 pair2132 2132 pair_query2132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2132 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2081 pair2132 47 60 50 57 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query2081.permutations
    pair_query2132.permutations (row_hnum_of_cached_queries integerGrams directData pair2081 pair2132 2081 2132 129 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2081 pair_query2132 holo_map129 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 57 60 128 1 8 9 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3199 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 57 50 60 1 1 20 23 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3206 ordered_query3410
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0823 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 57 47 1 1 33 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4070 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 50 47 128 1 19 18 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4077
    ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0778 (by decide +kernel) )) scalar047_02)

theorem coefficient_2082_0041 :
    rowColumnCheck integerGrams directData pair2082 41 = true :=
  row_decoded_column integerGrams directData pair2082 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0041 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair0041 47 61 0 41 0 0 0 0 0 pair_query2082.permutations pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair0041 2082 41 5 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 41
    61 17 1 10 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0424 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 0 61 20 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 41 47 20 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4087 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 0 47 17 1 34 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4128 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1360 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_0295 :
    rowColumnCheck integerGrams directData pair2082 295 = true :=
  row_decoded_column integerGrams directData pair2082 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair0295 47 61 4 37 0 0 0 0 0 pair_query2082.permutations pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair0295 2082 295 5 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4
    37 61 21 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 37 4 61 16 1 20 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 37 47 16 1 14 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4091 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 4 47 21 2 25 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4124 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_0358 :
    rowColumnCheck integerGrams directData pair2082 358 = true :=
  row_decoded_column integerGrams directData pair2082 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0358 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair0358 47 61 5 38 0 0 0 0 0 pair_query2082.permutations pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair0358 2082 358 5 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 5
    38 61 29 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3154 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 38 5 61 24 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 5 38 47 24 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4092 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 5 47 29 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4125 ordered_query0382 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_0420 :
    rowColumnCheck integerGrams directData pair2082 420 = true :=
  row_decoded_column integerGrams directData pair2082 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair0420 47 61 6 39 0 0 0 0 0 pair_query2082.permutations pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair0420 2082 420 5 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6
    39 61 157 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 6 61 152 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 39 47 152 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4093 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 6 47 157 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4126 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_0481 :
    rowColumnCheck integerGrams directData pair2082 481 = true :=
  row_decoded_column integerGrams directData pair2082 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0481 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair0481 47 61 7 40 0 0 0 0 0 pair_query2082.permutations pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair0481 2082 481 5 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7
    40 61 149 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 7 61 144 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 40 47 144 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4094 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 7 47 149 3 17 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4127 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_0543 :
    rowColumnCheck integerGrams directData pair2082 543 = true :=
  row_decoded_column integerGrams directData pair2082 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0543 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082
    pair0543 47 61 8 43 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query2082.permutations pair_query0543.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2082 pair0543 2082 543 5 2 10 8 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0543 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 43 61 85 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query3157 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 8 61 80 2 20 8 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3192 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 43 47 80 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4095
    ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 8 47 85 2 26 1 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4130 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) )) scalar047_01)

theorem coefficient_2082_0768 :
    rowColumnCheck integerGrams directData pair2082 768 = true :=
  row_decoded_column integerGrams directData pair2082 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0768 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2082 pair0768 47 61 12 42 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query2082.permutations
    pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData pair2082 pair0768 2082 768 5 2 10 9 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2082
    pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 42 61 81 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3161 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    42 12 61 84 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3191 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 42 47 84 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query4099 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 42 12 47 81 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4129 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_2082_1174 :
    rowColumnCheck integerGrams directData pair2082 1174 = true :=
  row_decoded_column integerGrams directData pair2082 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair1174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair1174 47 61 20 44 0 0 0 0 0 pair_query2082.permutations pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair1174 2082 1174 5 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20
    44 61 23 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query3009 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 20 61 18 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query1401 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 20 44 47 18 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4107 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 20 47 23 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4131 ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

theorem coefficient_2082_1476 :
    rowColumnCheck integerGrams directData pair2082 1476 = true :=
  row_decoded_column integerGrams directData pair2082 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair1476 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2082 pair1476 47 61 27 45 0 0 0 0 0 pair_query2082.permutations pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2082 pair1476 2082 1476 5 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2082 pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27
    45 61 55 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query3076 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 27 61 50 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query1870 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 27 45 47 50 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4114 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 45 27 47 55 3 16 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4132 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0290 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
