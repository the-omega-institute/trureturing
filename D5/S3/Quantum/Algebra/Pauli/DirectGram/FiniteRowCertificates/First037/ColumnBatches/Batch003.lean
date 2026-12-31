/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch003.coefficient_1822_1204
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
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

theorem coefficient_1822_1204 :
    rowColumnCheck integerGrams directData pair1822 1204 = true :=
  row_decoded_column integerGrams directData pair1822 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair1204 37 46 21 28 0 0 0 0 0 pair_query1822.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair1204 1822 1204 32 1 7 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 21 28 46 71 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2500 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 28 21 46 103 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2507 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 28 37 103 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3103 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 21 37 71 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3110 ordered_query1444 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_1250 :
    rowColumnCheck integerGrams directData pair1822 1250 = true :=
  row_decoded_column integerGrams directData pair1822 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair1250 37 46 22 29 0 0 0 0 0 pair_query1822.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair1250 1822 1250 32 1 7 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 22 29 46 67 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2501 ordered_query1989 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 29 22 46 99 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2508 ordered_query1520 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 22 29 37 99 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3104 ordered_query1980 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 29 22 37 67 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3111 ordered_query1511 mixed_map067
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_1822 :
    rowColumnCheck integerGrams directData pair1822 1822 = true :=
  row_decoded_column integerGrams directData pair1822 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1822 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1822 pair1822 37 46 37 46 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1822.permutations
    pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData pair1822 pair1822 1822 1822 32 1 7 7 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1822
    pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 46 46 0 0 37 46 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2516 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2525 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 46 37 46 32 1 7 7 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2525 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 46 37 32 1 17 17 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3119 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 46 37 37 0 0 46 37 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3128 ordered_query2516
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3119 (by decide +kernel) )) scalar057_06)

theorem coefficient_1822_2003 :
    rowColumnCheck integerGrams directData pair1822 2003 = true :=
  row_decoded_column integerGrams directData pair1822 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair2003 37 46 44 45 0 0 0 0 0 pair_query1822.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair2003 1822 2003 32 1 7 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 44 45 46 2 1 7 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2523 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0307 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 45 44 46 34 1 7 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2524 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 45 37 34 1 37 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query3052
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 44 37 2 1 37 17 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3127 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1497 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_2077 :
    rowColumnCheck integerGrams directData pair1822 2077 = true :=
  row_decoded_column integerGrams directData pair1822 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2077 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1822 pair2077 37 46 47 56 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1822.permutations
    pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData pair1822 pair2077 1822 2077 32 1 7 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1822
    pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 56 46 16 1 30 29 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2526 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 56 47 46 48 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2535 ordered_query3195
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 47 56 37 48 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3129 ordered_query3789 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 47 37 16 1 39 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3138 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_1822_2188 :
    rowColumnCheck integerGrams directData pair1822 2188 = true :=
  row_decoded_column integerGrams directData pair1822 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair2188 37 46 54 55 0 0 0 0 0 pair_query1822.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair2188 1822 2188 32 1 7 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 54 55 46 18 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2533 ordered_query3731 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 55 54 46 50 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2534 ordered_query3664 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 54 55 37 50 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3136 ordered_query3722 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 55
    54 37 18 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3137 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1822_2232 :
    rowColumnCheck integerGrams directData pair1822 2232 = true :=
  row_decoded_column integerGrams directData pair1822 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2232 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1822 pair2232 37 46 57 66 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1822.permutations
    pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData pair1822 pair2232 1822 2232 32 1 7 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1822
    pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 66 46 17 1 20 39 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2536 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 66 57 46 49 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2545 ordered_query3865
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 57 66 37 49 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3139 ordered_query4459 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 57 37 17 1 29 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3148 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_1822_2273 :
    rowColumnCheck integerGrams directData pair1822 2273 = true :=
  row_decoded_column integerGrams directData pair1822 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair2273 37 46 64 65 0 0 0 0 0 pair_query1822.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair2273 1822 2273 32 1 7 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 64 65 46 19 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2543 ordered_query4401 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 65 64 46 51 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2544 ordered_query4334 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 64 65 37 51 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3146 ordered_query4392 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 65
    64 37 19 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3147 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1823_0057 :
    rowColumnCheck integerGrams directData pair1823 57 = true :=
  row_decoded_column integerGrams directData pair1823 pair0057 57 pair_query0057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0057 37 47 0 57 0 0 0 0 0 pair_query1823.permutations pair_query0057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0057 1823 57 16 1 10 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    0 57 47 1 1 10 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2479 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0430 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 57 0 47 17 1 20 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2536 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0800 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 57 37 17 1 10 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 0 37 1 1 20 0 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0800 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_0124 :
    rowColumnCheck integerGrams directData pair1823 124 = true :=
  row_decoded_column integerGrams directData pair1823 pair0124 124 pair_query0124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0124 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0124 37 47 1 58 0 0 0 0 0 pair_query1823.permutations pair_query0124.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0124 1823 124 16 1 10 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0124 holo_map016 holo_dim1 holo_nums1 entry_holo1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    1 58 47 9 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2480 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 58 1 47 25 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2537 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 58 37 25 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3150 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 58 1 37 9 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207 ordered_query0104 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_0190 :
    rowColumnCheck integerGrams directData pair1823 190 = true :=
  row_decoded_column integerGrams directData pair1823 pair0190 190 pair_query0190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0190 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0190 37 47 2 59 0 0 0 0 0 pair_query1823.permutations pair_query0190.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0190 1823 190 16 1 10 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0190 holo_map016 holo_dim1 holo_nums1 entry_holo1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    2 59 47 137 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2481 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 59 2 47 153 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2538 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 59 37 153 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3151 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 2 37 137 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3208 ordered_query0171 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_0255 :
    rowColumnCheck integerGrams directData pair1823 255 = true :=
  row_decoded_column integerGrams directData pair1823 pair0255 255 pair_query0255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0255 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0255 37 47 3 60 0 0 0 0 0 pair_query1823.permutations pair_query0255.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0255 1823 255 16 1 10 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0255 holo_map016 holo_dim1 holo_nums1 entry_holo1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    3 60 47 129 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2482 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 60 3 47 145 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2539 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 60 37 145 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3152 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 3 37 129 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3209 ordered_query0238 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_0319 :
    rowColumnCheck integerGrams directData pair1823 319 = true :=
  row_decoded_column integerGrams directData pair1823 pair0319 319 pair_query0319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0319 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0319 37 47 4 61 0 0 0 0 0 pair_query1823.permutations pair_query0319.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0319 1823 319 16 1 10 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0319 holo_map016 holo_dim1 holo_nums1 entry_holo1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    4 61 47 5 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2483 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 61 4 47 21 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 61 37 21 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 4 37 5 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210 ordered_query0305 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_0562 :
    rowColumnCheck integerGrams directData pair1823 562 = true :=
  row_decoded_column integerGrams directData pair1823 pair0562 562 pair_query0562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0562 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0562 37 47 8 62 0 0 0 0 0 pair_query1823.permutations pair_query0562.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0562 1823 562 16 1 10 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0562 holo_map016 holo_dim1 holo_nums1 entry_holo1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    8 62 47 69 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2487 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 62 8 47 85 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2541 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 62 37 85 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 8 37 69 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3211 ordered_query0573 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_0789 :
    rowColumnCheck integerGrams directData pair1823 789 = true :=
  row_decoded_column integerGrams directData pair1823 pair0789 789 pair_query0789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair0789 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair0789 37 47 12 63 0 0 0 0 0 pair_query1823.permutations pair_query0789.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair0789 1823 789 16 1 10 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query0789 holo_map016 holo_dim1 holo_nums1 entry_holo1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    12 63 47 65 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2491 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 63 12 47 81 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2542 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 63 37 81 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 12 37 65 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3212 ordered_query0841 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_1000 :
    rowColumnCheck integerGrams directData pair1823 1000 = true :=
  row_decoded_column integerGrams directData pair1823 pair1000 1000 pair_query1000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1000 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair1000 37 47 16 64 0 0 0 0 0 pair_query1823.permutations pair_query1000.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair1000 1823 1000 16 1 10 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query1000 holo_map016 holo_dim1 holo_nums1 entry_holo1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 16 64 47 3 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2495 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 64 16 47 19 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2543 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 64 37 19 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3165 ordered_query4325
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 16 37 3 2 20 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3213 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_1330 :
    rowColumnCheck integerGrams directData pair1823 1330 = true :=
  row_decoded_column integerGrams directData pair1823 pair1330 1330 pair_query1330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1330 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair1330 37 47 23 65 0 0 0 0 0 pair_query1823.permutations pair_query1330.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair1330 1823 1330 16 1 10 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query1330 holo_map016 holo_dim1 holo_nums1 entry_holo1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 23 65 47 35 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2502 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 65 23 47 51 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2544 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 65 37 51 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3172 ordered_query4392
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 65 23 37 35 2 20 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3214 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_1611 :
    rowColumnCheck integerGrams directData pair1823 1611 = true :=
  row_decoded_column integerGrams directData pair1823 pair1611 1611 pair_query1611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1611 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823 pair1611 37 47 30 66 0 0 0 0 0 pair_query1823.permutations pair_query1611.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1823 pair1611 1823 1611 16 1 10 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query1611 holo_map016 holo_dim1 holo_nums1 entry_holo1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 30 66 47 33 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2509 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 66 30 47 49 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2545 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 66 37 49 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3179 ordered_query4459
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 66 30 37 33 2 20 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3215 ordered_query2047 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1823_1823 :
    rowColumnCheck integerGrams directData pair1823 1823 = true :=
  row_decoded_column integerGrams directData pair1823 pair1823 1823 pair_query1823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1823 23865452385123749400000000000 16 4 (34602567905933968974342489180 +
    (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1823
    pair1823 37 47 37 47 34602567905933968974342489180 38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080 pair_query1823.permutations pair_query1823.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1823 pair1823 1823 1823 16 1 10 10 20 (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180 _ _ IntegerQuarticData.holo1 pair_query1823 pair_query1823 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 47 47 0 0 37 47 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
    ordered_query2516 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47
    37 47 16 1 30 30 40 (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query2526 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 47 37 16 1 20 20 40 (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330
    IntegerQuarticData.mixed1 ordered_query3186 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0820 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 47 37 37 0 0 47 37 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0 ordered_query3196 ordered_query2516 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3186 (by decide +kernel) )) scalar047_04)

theorem coefficient_1823_1853 :
    rowColumnCheck integerGrams directData pair1823 1853 = true :=
  row_decoded_column integerGrams directData pair1823 pair1853 1853 pair_query1853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1853 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair1853 37 47 38 48 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query1853.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair1853 1823 1853 16 1 10 11 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query1853 holo_map016 holo_dim1 holo_nums1 entry_holo1_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 48 47 8 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2517 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 48 38 47 24 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2527 ordered_query2593
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 38 48 37 24 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3187 ordered_query3253 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 38 37 8 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3197
    ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_1882 :
    rowColumnCheck integerGrams directData pair1823 1882 = true :=
  row_decoded_column integerGrams directData pair1823 pair1882 1882 pair_query1882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1882 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair1882 37 47 39 49 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query1882.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair1882 1823 1882 16 1 10 12 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query1882 holo_map016 holo_dim1 holo_nums1 entry_holo1_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 49 47 136 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2518 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 49 39 47 152 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2528 ordered_query2660
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 49 37 152 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3188 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 39 37 136 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3198
    ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_1910 :
    rowColumnCheck integerGrams directData pair1823 1910 = true :=
  row_decoded_column integerGrams directData pair1823 pair1910 1910 pair_query1910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1910 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair1910 37 47 40 50 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query1910.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair1910 1823 1910 16 1 10 13 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query1910 holo_map016 holo_dim1 holo_nums1 entry_holo1_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 50 47 128 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2519 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 50 40 47 144 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2529 ordered_query2727
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 50 37 144 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3189 ordered_query3387 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 40 37 128 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3199
    ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_1937 :
    rowColumnCheck integerGrams directData pair1823 1937 = true :=
  row_decoded_column integerGrams directData pair1823 pair1937 1937 pair_query1937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1937 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair1937 37 47 41 51 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query1937.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair1937 1823 1937 16 1 10 14 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query1937 holo_map016 holo_dim1 holo_nums1 entry_holo1_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 51 47 4 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2520 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 51 41 47 20 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2530 ordered_query2794
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 51 37 20 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3190 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 41 37 4 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3200
    ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_1963 :
    rowColumnCheck integerGrams directData pair1823 1963 = true :=
  row_decoded_column integerGrams directData pair1823 pair1963 1963 pair_query1963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1963 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair1963 37 47 42 52 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query1963.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair1963 1823 1963 16 1 10 15 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query1963 holo_map016 holo_dim1 holo_nums1 entry_holo1_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 52 47 68 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2521 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 52 42 47 84 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2531 ordered_query2861
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 52 37 84 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3191 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 42 37 68 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3201
    ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_1988 :
    rowColumnCheck integerGrams directData pair1823 1988 = true :=
  row_decoded_column integerGrams directData pair1823 pair1988 1988 pair_query1988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair1988 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair1988 37 47 43 53 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query1988.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair1988 1823 1988 16 1 10 16 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query1988 holo_map016 holo_dim1 holo_nums1 entry_holo1_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 53 47 64 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2522 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 53 43 47 80 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2532 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 53 37 80 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3192 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 43 37 64 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3202
    ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_2012 :
    rowColumnCheck integerGrams directData pair1823 2012 = true :=
  row_decoded_column integerGrams directData pair1823 pair2012 2012 pair_query2012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair2012 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair2012 37 47 44 54 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query2012.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair2012 1823 2012 16 1 10 17 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query2012 holo_map016 holo_dim1 holo_nums1 entry_holo1_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 44 54 47 2 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2523 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 54 44 47 18 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2533 ordered_query2995
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 44 54 37 18 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3193 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 44 37 2 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3203
    ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_2035 :
    rowColumnCheck integerGrams directData pair1823 2035 = true :=
  row_decoded_column integerGrams directData pair1823 pair2035 2035 pair_query2035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair2035 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair2035 37 47 45 55 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query2035.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair2035 1823 2035 16 1 10 18 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query2035 holo_map016 holo_dim1 holo_nums1 entry_holo1_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 55 47 34 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2524 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 55 45 47 50 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2534 ordered_query3062
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 45 55 37 50 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3194 ordered_query3722 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 45 37 34 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3204
    ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1823_2057 :
    rowColumnCheck integerGrams directData pair1823 2057 = true :=
  row_decoded_column integerGrams directData pair1823 pair2057 2057 pair_query2057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1823 pair2057 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1823 pair2057 37 47 46 56 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1823.permutations
    pair_query2057.permutations (row_hnum_of_cached_queries integerGrams directData pair1823 pair2057 1823 2057 16 1 10 19 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1823 pair_query2057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 56 47 32 1 7 18 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2525 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 56 46 47 48 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2535 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 46 56 37 48 2 20 21 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3195 ordered_query3789 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 46 37 32 1 8 17 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3205
    ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0337 (by decide +kernel) )) scalar065_11)

theorem coefficient_1824_0058 :
    rowColumnCheck integerGrams directData pair1824 58 = true :=
  row_decoded_column integerGrams directData pair1824 pair0058 58 pair_query0058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair0058 37 48 0 58 0 0 0 0 0 pair_query1824.permutations pair_query0058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair0058 1824 58 24 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0058 holo_map024 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    0 58 48 1 1 10 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2479 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0431 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 58 0 48 25 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2537 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 58 37 25 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3216 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 0 37 1 1 21 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3274 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_0123 :
    rowColumnCheck integerGrams directData pair1824 123 = true :=
  row_decoded_column integerGrams directData pair1824 pair0123 123 pair_query0123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0123 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair0123 37 48 1 57 0 0 0 0 0 pair_query1824.permutations pair_query0123.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair0123 1824 123 24 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0123 holo_map024 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    1 57 48 9 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2480 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 57 1 48 17 1 20 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2536 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 57 37 17 1 11 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3217 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 57 1 37 9 2 21 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3273 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_0191 :
    rowColumnCheck integerGrams directData pair1824 191 = true :=
  row_decoded_column integerGrams directData pair1824 pair0191 191 pair_query0191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0191 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824
    pair0191 37 48 2 60 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query1824.permutations pair_query0191.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1824 pair0191 1824 191 24 2 11 8 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0191 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 60 48 137 2 10 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query2481 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 60 2 48 145 2 20 8 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2539 ordered_query0182 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 60 37 145 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3218 ordered_query4057
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 60 2 37 137 2 22 1 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3276 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) )) scalar047_01)

theorem coefficient_1824_0254 :
    rowColumnCheck integerGrams directData pair1824 254 = true :=
  row_decoded_column integerGrams directData pair1824 pair0254 254 pair_query0254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0254 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1824 pair0254 37 48 3 59 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query1824.permutations
    pair_query0254.permutations (row_hnum_of_cached_queries integerGrams directData pair1824 pair0254 1824 254 24 2 11 9 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1824
    pair_query0254 holo_map024 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 59 48 129 2 10 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2482 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    59 3 48 153 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2538 ordered_query0249 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3 59 37 153 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3219 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    59 3 37 129 2 23 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3275 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) )) scalar047_00)

theorem coefficient_1824_0381 :
    rowColumnCheck integerGrams directData pair1824 381 = true :=
  row_decoded_column integerGrams directData pair1824 pair0381 381 pair_query0381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0381 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair0381 37 48 5 61 0 0 0 0 0 pair_query1824.permutations pair_query0381.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair0381 1824 381 24 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0381 holo_map024 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    5 61 48 13 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2484 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 61 5 48 21 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 61 37 21 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3221 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 61 5 37 13 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3277 ordered_query0372 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_0620 :
    rowColumnCheck integerGrams directData pair1824 620 = true :=
  row_decoded_column integerGrams directData pair1824 pair0620 620 pair_query0620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0620 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair0620 37 48 9 62 0 0 0 0 0 pair_query1824.permutations pair_query0620.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair0620 1824 620 24 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0620 holo_map024 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    9 62 48 77 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2488 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 62 9 48 85 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2541 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 62 37 85 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3225 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 62 9 37 77 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3278 ordered_query0640 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_0843 :
    rowColumnCheck integerGrams directData pair1824 843 = true :=
  row_decoded_column integerGrams directData pair1824 pair0843 843 pair_query0843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair0843 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair0843 37 48 13 63 0 0 0 0 0 pair_query1824.permutations pair_query0843.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair0843 1824 843 24 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query0843 holo_map024 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    13 63 48 73 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2492 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 63 13 48 81 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2542 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 63 37 81 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3229 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 63 13 37 73 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3279 ordered_query0908 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_1050 :
    rowColumnCheck integerGrams directData pair1824 1050 = true :=
  row_decoded_column integerGrams directData pair1824 pair1050 1050 pair_query1050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair1050 37 48 17 64 0 0 0 0 0 pair_query1824.permutations pair_query1050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair1050 1824 1050 24 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1050 holo_map024 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 17 64 48 11 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2496 ordered_query4336 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 64 17 48 19 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2543 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 64 37 19 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3233 ordered_query4325
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 64 17 37 11 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3280 ordered_query1176 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_1373 :
    rowColumnCheck integerGrams directData pair1824 1373 = true :=
  row_decoded_column integerGrams directData pair1824 pair1373 1373 pair_query1373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1373 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair1373 37 48 24 65 0 0 0 0 0 pair_query1824.permutations pair_query1373.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair1373 1824 1373 24 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1373 holo_map024 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 24 65 48 43 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2503 ordered_query4403 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 65 24 48 51 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2544 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 24 65 37 51 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3240 ordered_query4392
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 65 24 37 43 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3281 ordered_query1645 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_1647 :
    rowColumnCheck integerGrams directData pair1824 1647 = true :=
  row_decoded_column integerGrams directData pair1824 pair1647 1647 pair_query1647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1647 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair1647 37 48 31 66 0 0 0 0 0 pair_query1824.permutations pair_query1647.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair1647 1824 1647 24 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1647 holo_map024 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 31 66 48 41 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2510 ordered_query4470 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 66 31 48 49 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2545 ordered_query2125 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 31 66 37 49 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3247 ordered_query4459
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 66 31 37 41 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3282 ordered_query2114 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_1824 :
    rowColumnCheck integerGrams directData pair1824 1824 = true :=
  row_decoded_column integerGrams directData pair1824 pair1824 1824 pair_query1824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1824 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1824 pair1824 37 48 37 48 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1824.permutations
    pair_query1824.permutations (row_hnum_of_cached_queries integerGrams directData pair1824 pair1824 1824 1824 24 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1824 pair_query1824 holo_map024 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 48 48 0 0 37 48 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2516 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 48 37 48 24 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2527 ordered_query2527
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 37 48 37 24 2 21 21 28 (-1) (-1)
    63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3253 ordered_query3253 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 37 37 0 0 48 37 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3264
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3253 (by decide +kernel) )) scalar047_03)

theorem coefficient_1824_1852 :
    rowColumnCheck integerGrams directData pair1824 1852 = true :=
  row_decoded_column integerGrams directData pair1824 pair1852 1852 pair_query1852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1852 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1824 pair1852 37 48 38 47 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query1824.permutations
    pair_query1852.permutations (row_hnum_of_cached_queries integerGrams directData pair1824 pair1852 1824 1852 24 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1824 pair_query1852 holo_map024 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 47 48 8 1 7 8 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2517 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 47 38 48 16 1 30 31 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2526 ordered_query2594
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 47 37 16 1 21 20 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3254 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0860 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 38 37 8 1 18 17 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3263
    ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0737 (by decide +kernel) )) scalar047_02)

theorem coefficient_1824_1883 :
    rowColumnCheck integerGrams directData pair1824 1883 = true :=
  row_decoded_column integerGrams directData pair1824 pair1883 1883 pair_query1883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1883 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair1883 37 48 39 50 0 0 0 0 0 pair_query1824.permutations pair_query1883.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair1883 1824 1883 24 2 11 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1883 holo_map024 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 37 39 50 48 136 1 7 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0318 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 50 39 48 144 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2529 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 50 37 144 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3255 ordered_query3387
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 39 37 136 1 28 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3266 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1137 (by decide +kernel) )) scalar065_10)

theorem coefficient_1824_1909 :
    rowColumnCheck integerGrams directData pair1824 1909 = true :=
  row_decoded_column integerGrams directData pair1824 pair1909 1909 pair_query1909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1824 pair1909 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1824 pair1909 37 48 40 49 0 0 0 0 0 pair_query1824.permutations pair_query1909.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1824 pair1909 1824 1909 24 2 11 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1824 pair_query1909 holo_map024 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 37 40 49 48 128 1 7 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0308 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 49 40 48 152 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2528 ordered_query2728 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 40 49 37 152 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3256 ordered_query3320
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 40 37 128 1 38 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3265 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1537 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_0059 :
    rowColumnCheck integerGrams directData pair1825 59 = true :=
  row_decoded_column integerGrams directData pair1825 pair0059 59 pair_query0059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0059 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair0059 37 49 0 59 0 0 0 0 0 pair_query1825.permutations pair_query0059.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair0059 1825 59 152 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0059 holo_map152 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    0 59 49 1 1 10 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2479 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0432 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 59 0 49 153 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2538 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 59 37 153 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3283 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 0 37 1 1 22 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3342 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0880 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_0126 :
    rowColumnCheck integerGrams directData pair1825 126 = true :=
  row_decoded_column integerGrams directData pair1825 pair0126 126 pair_query0126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0126 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1825 pair0126 37 49 1 60 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query1825.permutations
    pair_query0126.permutations (row_hnum_of_cached_queries integerGrams directData pair1825 pair0126 1825 126 152 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1825
    pair_query0126 holo_map152 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 60 49 9 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2480 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    60 1 49 145 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2539 ordered_query0116 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 1 60 37 145 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3284 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    60 1 37 9 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3343 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) )) scalar047_00)

theorem coefficient_1825_0188 :
    rowColumnCheck integerGrams directData pair1825 188 = true :=
  row_decoded_column integerGrams directData pair1825 pair0188 188 pair_query0188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair0188 37 49 2 57 0 0 0 0 0 pair_query1825.permutations pair_query0188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair0188 1825 188 152 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0188 holo_map152 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 2 57 49 137 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2481 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 57 2 49 17 1 20 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2536 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0802 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 57 37 17 1 12 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3285 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 57 2 37 137 2 21 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3340 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_0253 :
    rowColumnCheck integerGrams directData pair1825 253 = true :=
  row_decoded_column integerGrams directData pair1825 pair0253 253 pair_query0253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0253 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825
    pair0253 37 49 3 58 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query1825.permutations pair_query0253.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1825 pair0253 1825 253 152 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0253
    holo_map152 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 58 49 129 2 10 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query2482 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    58 3 49 25 2 20 9 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2537 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 3 58 37 25 2 18 25 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3286
    ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 3 37 129 2 22 1 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3341 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617
    (by decide +kernel) )) scalar047_01)

theorem coefficient_1825_0442 :
    rowColumnCheck integerGrams directData pair1825 442 = true :=
  row_decoded_column integerGrams directData pair1825 pair0442 442 pair_query0442.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0442 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair0442 37 49 6 61 0 0 0 0 0 pair_query1825.permutations pair_query0442.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair0442 1825 442 152 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0442 holo_map152 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 6 61 49 141 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 61 6 49 21 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 61 37 21 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3289 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 61 6 37 141 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3344 ordered_query0439 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_0677 :
    rowColumnCheck integerGrams directData pair1825 677 = true :=
  row_decoded_column integerGrams directData pair1825 pair0677 677 pair_query0677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0677 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair0677 37 49 10 62 0 0 0 0 0 pair_query1825.permutations pair_query0677.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair0677 1825 677 152 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0677 holo_map152 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 10 62 49 205 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2489 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 62 10 49 85 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2541 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 62 37 85 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3293 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 62 10 37 205 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3345 ordered_query0707 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_0896 :
    rowColumnCheck integerGrams directData pair1825 896 = true :=
  row_decoded_column integerGrams directData pair1825 pair0896 896 pair_query0896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair0896 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair0896 37 49 14 63 0 0 0 0 0 pair_query1825.permutations pair_query0896.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair0896 1825 896 152 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query0896 holo_map152 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 14 63 49 201 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2493 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 63 14 49 81 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2542 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 63 37 81 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3297 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 63 14 37 201 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3346 ordered_query0975 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_1099 :
    rowColumnCheck integerGrams directData pair1825 1099 = true :=
  row_decoded_column integerGrams directData pair1825 pair1099 1099 pair_query1099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair1099 37 49 18 64 0 0 0 0 0 pair_query1825.permutations pair_query1099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair1099 1825 1099 152 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1099 holo_map152 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 18 64 49 139 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2497 ordered_query4337 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 64 18 49 19 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2543 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 64 37 19 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3301 ordered_query4325
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 64 18 37 139 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3347 ordered_query1243 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_1415 :
    rowColumnCheck integerGrams directData pair1825 1415 = true :=
  row_decoded_column integerGrams directData pair1825 pair1415 1415 pair_query1415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1415 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair1415 37 49 25 65 0 0 0 0 0 pair_query1825.permutations pair_query1415.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair1415 1825 1415 152 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1415 holo_map152 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 25 65 49 171 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2504 ordered_query4404 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 65 25 49 51 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2544 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 25 65 37 51 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3308 ordered_query4392
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 65 25 37 171 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3348 ordered_query1712 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_1682 :
    rowColumnCheck integerGrams directData pair1825 1682 = true :=
  row_decoded_column integerGrams directData pair1825 pair1682 1682 pair_query1682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1682 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair1682 37 49 32 66 0 0 0 0 0 pair_query1825.permutations pair_query1682.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair1682 1825 1682 152 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1682 holo_map152 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 32 66 49 169 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2511 ordered_query4471 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 66 32 49 49 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2545 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 32 66 37 49 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3315 ordered_query4459
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 66 32 37 169 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3349 ordered_query2181 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_1825 :
    rowColumnCheck integerGrams directData pair1825 1825 = true :=
  row_decoded_column integerGrams directData pair1825 pair1825 1825 pair_query1825.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1825 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1825 pair1825 37 49 37 49 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1825.permutations
    pair_query1825.permutations (row_hnum_of_cached_queries integerGrams directData pair1825 pair1825 1825 1825 152 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1825 pair_query1825 holo_map152 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 49 49 0 0 37 49 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2516 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2528 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 49 37 49 152 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2528 ordered_query2528
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 49 37 152 2 21 21 28 (-1) (-1)
    63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3320 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 37 37 0 0 49 37 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3332
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3320 (by decide +kernel) )) scalar047_03)

theorem coefficient_1825_1855 :
    rowColumnCheck integerGrams directData pair1825 1855 = true :=
  row_decoded_column integerGrams directData pair1825 pair1855 1855 pair_query1855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1855 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair1855 37 49 38 50 0 0 0 0 0 pair_query1825.permutations pair_query1855.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair1855 1825 1855 152 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1855 holo_map152 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 38 50 49 8 1 7 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0318 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 50 38 49 144 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2529 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 50 37 144 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3321 ordered_query3387
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 38 37 8 1 28 17 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3333 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1137 (by decide +kernel) )) scalar065_10)

theorem coefficient_1825_1880 :
    rowColumnCheck integerGrams directData pair1825 1880 = true :=
  row_decoded_column integerGrams directData pair1825 pair1880 1880 pair_query1880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1880 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1825 pair1880 37 49 39 47 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query1825.permutations
    pair_query1880.permutations (row_hnum_of_cached_queries integerGrams directData pair1825 pair1880 1825 1880 152 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1825 pair_query1880 holo_map152 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 47 49 136 1 7 8 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2518 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 47 39 49 16 1 30 32 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2526 ordered_query2662
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 47 37 16 1 22 20 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3322 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0900 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 39 37 136 1 18 17 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3330
    ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0737 (by decide +kernel) )) scalar047_02)

theorem coefficient_1825_1908 :
    rowColumnCheck integerGrams directData pair1825 1908 = true :=
  row_decoded_column integerGrams directData pair1825 pair1908 1908 pair_query1908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1825 pair1908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1825 pair1908 37 49 40 48 0 0 0 0 0 pair_query1825.permutations pair_query1908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1825 pair1908 1825 1908 152 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1825 pair_query1908 holo_map152 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 40 48 49 128 1 7 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0318 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 48 40 49 24 2 24 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2527 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 48 37 24 2 22 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3323 ordered_query3253
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 40 37 128 1 28 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3331 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1137 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_0060 :
    rowColumnCheck integerGrams directData pair1826 60 = true :=
  row_decoded_column integerGrams directData pair1826 pair0060 60 pair_query0060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair0060 37 50 0 60 0 0 0 0 0 pair_query1826.permutations pair_query0060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair0060 1826 60 144 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0060 holo_map144 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    0 60 50 1 1 10 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2479 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 60 0 50 145 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2539 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 60 37 145 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3350 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 0 37 1 1 23 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3410 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_0125 :
    rowColumnCheck integerGrams directData pair1826 125 = true :=
  row_decoded_column integerGrams directData pair1826 pair0125 125 pair_query0125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0125 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826
    pair0125 37 50 1 59 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query1826.permutations pair_query0125.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1826 pair0125 1826 125 144 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0125
    holo_map144 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 59 50 9 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query2480 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 59 1 50 153 2 20 8 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2538 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 59 37 153 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3351 ordered_query3990
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 1 37 9 2 23 1 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3409 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645 (by decide +kernel) )) scalar047_01)

theorem coefficient_1826_0189 :
    rowColumnCheck integerGrams directData pair1826 189 = true :=
  row_decoded_column integerGrams directData pair1826 pair0189 189 pair_query0189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0189 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1826 pair0189 37 50 2 58 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query1826.permutations
    pair_query0189.permutations (row_hnum_of_cached_queries integerGrams directData pair1826 pair0189 1826 189 144 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1826
    pair_query0189 holo_map144 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 58 50 137 2 10 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2481 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    58 2 50 25 2 20 8 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2537 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 58 37 25 2 19 25 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3352
    ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 58 2 37 137 2 23 1 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3408 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645
    (by decide +kernel) )) scalar047_00)

theorem coefficient_1826_0252 :
    rowColumnCheck integerGrams directData pair1826 252 = true :=
  row_decoded_column integerGrams directData pair1826 pair0252 252 pair_query0252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair0252 37 50 3 57 0 0 0 0 0 pair_query1826.permutations pair_query0252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair0252 1826 252 144 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0252 holo_map144 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 3 57 50 129 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2482 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 57 3 50 17 1 20 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2536 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0803 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 57 37 17 1 13 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3353 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 3 37 129 2 21 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3407 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_0502 :
    rowColumnCheck integerGrams directData pair1826 502 = true :=
  row_decoded_column integerGrams directData pair1826 pair0502 502 pair_query0502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0502 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair0502 37 50 7 61 0 0 0 0 0 pair_query1826.permutations pair_query0502.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair0502 1826 502 144 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0502 holo_map144 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 7 61 50 133 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2486 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 61 7 50 21 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 61 37 21 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3357 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 61 7 37 133 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3411 ordered_query0506 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_0733 :
    rowColumnCheck integerGrams directData pair1826 733 = true :=
  row_decoded_column integerGrams directData pair1826 pair0733 733 pair_query0733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0733 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair0733 37 50 11 62 0 0 0 0 0 pair_query1826.permutations pair_query0733.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair0733 1826 733 144 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0733 holo_map144 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 11 62 50 197 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2490 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 62 11 50 85 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2541 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 62 37 85 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3361 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 11 37 197 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3412 ordered_query0774 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_0948 :
    rowColumnCheck integerGrams directData pair1826 948 = true :=
  row_decoded_column integerGrams directData pair1826 pair0948 948 pair_query0948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair0948 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair0948 37 50 15 63 0 0 0 0 0 pair_query1826.permutations pair_query0948.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair0948 1826 948 144 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query0948 holo_map144 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 15 63 50 193 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2494 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 63 15 50 81 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2542 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 63 37 81 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3365 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 15 37 193 3 14 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3413 ordered_query1042 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_1147 :
    rowColumnCheck integerGrams directData pair1826 1147 = true :=
  row_decoded_column integerGrams directData pair1826 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1147 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair1147 37 50 19 64 0 0 0 0 0 pair_query1826.permutations pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair1147 1826 1147 144 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 19 64 50 131 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2498 ordered_query4338 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 64 19 50 19 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2543 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 19 64 37 19 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3369 ordered_query4325
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 64 19 37 131 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3414 ordered_query1310 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_1456 :
    rowColumnCheck integerGrams directData pair1826 1456 = true :=
  row_decoded_column integerGrams directData pair1826 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair1456 37 50 26 65 0 0 0 0 0 pair_query1826.permutations pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair1456 1826 1456 144 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 26 65 50 163 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2505 ordered_query4405 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 65 26 50 51 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2544 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 26 65 37 51 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3376 ordered_query4392
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 65 26 37 163 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3415 ordered_query1779 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_1716 :
    rowColumnCheck integerGrams directData pair1826 1716 = true :=
  row_decoded_column integerGrams directData pair1826 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1716 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair1716 37 50 33 66 0 0 0 0 0 pair_query1826.permutations pair_query1716.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair1716 1826 1716 144 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query1716 holo_map144 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 33 66 50 161 3 7 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2512 ordered_query4472 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 66 33 50 49 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2545 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 33 66 37 49 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3383 ordered_query4459
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 66 33 37 161 3 14 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3416 ordered_query2248 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_1826 :
    rowColumnCheck integerGrams directData pair1826 1826 = true :=
  row_decoded_column integerGrams directData pair1826 pair1826 1826 pair_query1826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1826 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1826 pair1826 37 50 37 50 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query1826.permutations
    pair_query1826.permutations (row_hnum_of_cached_queries integerGrams directData pair1826 pair1826 1826 1826 144 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1826 pair_query1826 holo_map144 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 50 50 0 0 37 50 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2516 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2529 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 50 37 50 144 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2529 ordered_query2529
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 50 37 144 2 21 21 28 (-1) (-1)
    63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3387 ordered_query3387 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 37 37 0 0 50 37 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3400
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3387 (by decide +kernel) )) scalar047_03)

theorem coefficient_1826_1854 :
    rowColumnCheck integerGrams directData pair1826 1854 = true :=
  row_decoded_column integerGrams directData pair1826 pair1854 1854 pair_query1854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1854 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair1854 37 50 38 49 0 0 0 0 0 pair_query1826.permutations pair_query1854.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair1854 1826 1854 144 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query1854 holo_map144 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 38 49 50 8 1 7 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0308 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 49 38 50 152 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2528 ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 49 37 152 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3388 ordered_query3320
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 38 37 8 1 38 17 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3399 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1537 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_1881 :
    rowColumnCheck integerGrams directData pair1826 1881 = true :=
  row_decoded_column integerGrams directData pair1826 pair1881 1881 pair_query1881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1881 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1826 pair1881 37 50 39 48 0 0 0 0 0 pair_query1826.permutations pair_query1881.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1826 pair1881 1826 1881 144 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1826 pair_query1881 holo_map144 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 39 48 50 136 1 7 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0308 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 48 39 50 24 2 24 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2527 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 48 37 24 2 23 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3389 ordered_query3253
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 39 37 136 1 38 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3398 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1537 (by decide +kernel) )) scalar065_10)

theorem coefficient_1826_1907 :
    rowColumnCheck integerGrams directData pair1826 1907 = true :=
  row_decoded_column integerGrams directData pair1826 pair1907 1907 pair_query1907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1826 pair1907 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1826 pair1907 37 50 40 47 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query1826.permutations
    pair_query1907.permutations (row_hnum_of_cached_queries integerGrams directData pair1826 pair1907 1826 1907 144 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1826 pair_query1907 holo_map144 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 47 50 128 1 7 8 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2519 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 47 40 50 16 1 30 33 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2526 ordered_query2730
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 47 37 16 1 23 20 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3390 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0940 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 40 37 128 1 18 17 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3397
    ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0737 (by decide +kernel) )) scalar047_02)

theorem coefficient_1827_0061 :
    rowColumnCheck integerGrams directData pair1827 61 = true :=
  row_decoded_column integerGrams directData pair1827 pair0061 61 pair_query0061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1827 pair0061 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1827 pair0061 37 51 0 61 0 0 0 0 0 pair_query1827.permutations pair_query0061.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1827 pair0061 1827 61 20 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1827 pair_query0061 holo_map020 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    0 61 51 1 1 10 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2479 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 61 0 51 21 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 61 37 21 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 0 37 1 1 24 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3478 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) )) scalar065_10)

theorem coefficient_1827_0315 :
    rowColumnCheck integerGrams directData pair1827 315 = true :=
  row_decoded_column integerGrams directData pair1827 pair0315 315 pair_query0315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1827 pair0315 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1827 pair0315 37 51 4 57 0 0 0 0 0 pair_query1827.permutations pair_query0315.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1827 pair0315 1827 315 20 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1827 pair_query0315 holo_map020 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    4 57 51 5 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2483 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 57 4 51 17 1 20 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2536 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 57 37 17 1 14 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 4 37 5 2 21 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3474 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_1827_0378 :
    rowColumnCheck integerGrams directData pair1827 378 = true :=
  row_decoded_column integerGrams directData pair1827 pair0378 378 pair_query0378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1827 pair0378 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1827 pair0378 37 51 5 58 0 0 0 0 0 pair_query1827.permutations pair_query0378.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1827 pair0378 1827 378 20 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1827 pair_query0378 holo_map020 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    5 58 51 13 3 7 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2484 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 58 5 51 25 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2537 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 58 37 25 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3422 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 5 37 13 3 15 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3475 ordered_query0372 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0272 (by decide +kernel) )) scalar065_10)

theorem coefficient_1827_0440 :
    rowColumnCheck integerGrams directData pair1827 440 = true :=
  row_decoded_column integerGrams directData pair1827 pair0440 440 pair_query0440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1827 pair0440 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1827 pair0440 37 51 6 59 0 0 0 0 0 pair_query1827.permutations pair_query0440.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1827 pair0440 1827 440 20 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1827 pair_query0440 holo_map020 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    6 59 51 141 3 7 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 59 6 51 153 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2538 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 59 37 153 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3423 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 6 37 141 3 15 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3476 ordered_query0439 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0272 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
