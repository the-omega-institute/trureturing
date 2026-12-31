/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch005.coefficient_0762_0292
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0762_0292 :
    rowColumnCheck integerGrams directData pair0762 292 = true :=
  row_decoded_column integerGrams directData pair0762 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair0292 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0762 pair0292 12 36 4 34 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0762.permutations
    pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData pair0762 pair0292 762 292 32 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0762
    pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 34 36 68 1 30 26 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0808 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 34 4 36 100 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0838 ordered_query0304
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 34 12 100 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2416 ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 4 12 68 1 36 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2446
    ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_0762_0535 :
    rowColumnCheck integerGrams directData pair0762 535 = true :=
  row_decoded_column integerGrams directData pair0762 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair0535 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0762 pair0535 12 36 8 35 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0762.permutations
    pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData pair0762 pair0535 762 535 32 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0762
    pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 35 36 4 1 30 26 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    35 8 36 36 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0839 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 35 12 36 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2420 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 35 8 12 4 1 36 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2447 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_0762_0762 :
    rowColumnCheck integerGrams directData pair0762 762 = true :=
  row_decoded_column integerGrams directData pair0762 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair0762 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0762 pair0762 12 36 12 36 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0762.permutations
    pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData pair0762 pair0762 762 762 32 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0762
    pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 36 36 0 0 12 36 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0840 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 36 12 36 32 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0840 ordered_query0840 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 36 12 32 1 16 16 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2424 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 36 12 12 0 0 36 12 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2448 ordered_query0816
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2424 (by decide +kernel) )) scalar057_06)

theorem coefficient_0762_0959 :
    rowColumnCheck integerGrams directData pair0762 959 = true :=
  row_decoded_column integerGrams directData pair0762 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair0959 12 36 16 23 0 0 0 0 0 pair_query0762.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair0959 762 959 32 1 6 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    16 23 36 66 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0820 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 23 16 36 98 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0827 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 23 12 98 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2428 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 16 12 66 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2435 ordered_query1084 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1010 :
    rowColumnCheck integerGrams directData pair0762 1010 = true :=
  row_decoded_column integerGrams directData pair0762 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair1010 12 36 17 24 0 0 0 0 0 pair_query0762.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair1010 762 1010 32 1 6 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    17 24 36 74 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0821 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 24 17 36 106 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0828 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 24 12 106 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2429 ordered_query1620 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 17 12 74 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2436 ordered_query1151 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1060 :
    rowColumnCheck integerGrams directData pair0762 1060 = true :=
  row_decoded_column integerGrams directData pair0762 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair1060 12 36 18 25 0 0 0 0 0 pair_query0762.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair1060 762 1060 32 1 6 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    18 25 36 202 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0822 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 25 18 36 234 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0829 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 25 12 234 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2430 ordered_query1687 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 18 12 202 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2437 ordered_query1218 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1109 :
    rowColumnCheck integerGrams directData pair0762 1109 = true :=
  row_decoded_column integerGrams directData pair0762 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair1109 12 36 19 26 0 0 0 0 0 pair_query0762.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair1109 762 1109 32 1 6 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    19 26 36 194 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0823 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 26 19 36 226 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0830 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 26 12 226 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2431 ordered_query1754 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 19 12 194 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2438 ordered_query1285 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1157 :
    rowColumnCheck integerGrams directData pair0762 1157 = true :=
  row_decoded_column integerGrams directData pair0762 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair1157 12 36 20 27 0 0 0 0 0 pair_query0762.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair1157 762 1157 32 1 6 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    20 27 36 70 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 27 20 36 102 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 27 12 102 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2432 ordered_query1821 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 20 12 70 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2439 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1204 :
    rowColumnCheck integerGrams directData pair0762 1204 = true :=
  row_decoded_column integerGrams directData pair0762 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair1204 12 36 21 28 0 0 0 0 0 pair_query0762.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair1204 762 1204 32 1 6 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    21 28 36 6 2 9 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 28 21 36 38 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 28 12 38 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2433 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 21 12 6 2 27 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2440 ordered_query1419 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1250 :
    rowColumnCheck integerGrams directData pair0762 1250 = true :=
  row_decoded_column integerGrams directData pair0762 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair1250 12 36 22 29 0 0 0 0 0 pair_query0762.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair1250 762 1250 32 1 6 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 29 36 2 1 6 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0826 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 29 22 36 34 1 6 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 29 12 34 1 36 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2434 ordered_query1955
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 22 12 2 1 36 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1456 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_1822 :
    rowColumnCheck integerGrams directData pair0762 1822 = true :=
  row_decoded_column integerGrams directData pair0762 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair1822 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762
    pair1822 12 36 37 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0762.permutations pair_query1822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0762 pair1822 762 1822 32 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0762 pair_query1822 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 46 36 65 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0841 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 46 37 36 97 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0850 ordered_query2515 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 37 46 12 97 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2449
    ordered_query3094 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 37 12 65 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2458 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0762_2003 :
    rowColumnCheck integerGrams directData pair0762 2003 = true :=
  row_decoded_column integerGrams directData pair0762 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair2003 12 36 44 45 0 0 0 0 0 pair_query0762.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair2003 762 2003 32 1 6 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    44 45 36 67 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query3051 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 45 44 36 99 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query2984 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 44 45 12 99 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2456 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 45 44 12 67 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2457 ordered_query2960 mixed_map067
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_2077 :
    rowColumnCheck integerGrams directData pair0762 2077 = true :=
  row_decoded_column integerGrams directData pair0762 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair2077 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762
    pair2077 12 36 47 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0762.permutations pair_query2077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0762 pair2077 762 2077 32 1 6 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0762 pair_query2077 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 56 36 81 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0851 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 56 47 36 113 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0860 ordered_query3185 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 47 56 12 113 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2459
    ordered_query3764 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 47 12 81 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2468 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0762_2188 :
    rowColumnCheck integerGrams directData pair0762 2188 = true :=
  row_decoded_column integerGrams directData pair0762 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair2188 12 36 54 55 0 0 0 0 0 pair_query0762.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair2188 762 2188 32 1 6 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    54 55 36 83 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query3721 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 55 54 36 115 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query3654 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 54 55 12 115 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2466 ordered_query3697 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 55 54 12 83 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2467 ordered_query3630 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0762_2232 :
    rowColumnCheck integerGrams directData pair0762 2232 = true :=
  row_decoded_column integerGrams directData pair0762 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair2232 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762
    pair2232 12 36 57 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0762.permutations pair_query2232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0762 pair2232 762 2232 32 1 6 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0762 pair_query2232 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 66 36 80 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0861 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 66
    57 36 112 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0870 ordered_query3855 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 57 66 12 112 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250
    IntegerQuarticData.mixed3 ordered_query2469 ordered_query4434 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 66 57 12 80 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2478 ordered_query3831 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0762_2273 :
    rowColumnCheck integerGrams directData pair0762 2273 = true :=
  row_decoded_column integerGrams directData pair0762 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0762 pair2273 12 36 64 65 0 0 0 0 0 pair_query0762.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0762 pair2273 762 2273 32 1 6 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0762 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    64 65 36 82 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0868 ordered_query4391 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 65 64 36 114 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0869 ordered_query4324 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 64 65 12 114 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2476 ordered_query4367
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 65 64 12 82 3 6 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2477 ordered_query4300 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0763_0043 :
    rowColumnCheck integerGrams directData pair0763 43 = true :=
  row_decoded_column integerGrams directData pair0763 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0043 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0763 pair0043 12 37 0 43 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0763.permutations
    pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair0043 763 43 65 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 43 37 64 1 10 17 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 0 37 1 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0847 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 43 12 1 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 43 0 12 64 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2522 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) )) scalar030_05)

theorem coefficient_0763_0300 :
    rowColumnCheck integerGrams directData pair0763 300 = true :=
  row_decoded_column integerGrams directData pair0763 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0763 pair0300 12 37 4 42 0 0 0 0 0 pair_query0763.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0763 pair0300 763 300 65 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0763 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4
    42 37 68 1 30 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 4 37 5 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 42 12 5 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 4 12 68 1 7 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) )) scalar065_10)

theorem coefficient_0763_0541 :
    rowColumnCheck integerGrams directData pair0763 541 = true :=
  row_decoded_column integerGrams directData pair0763 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0763 pair0541 12 37 8 41 0 0 0 0 0 pair_query0763.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0763 pair0541 763 541 65 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0763 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8
    41 37 4 1 30 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 41 8 37 69 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 41 12 69 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2487 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 8 12 4 1 7 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0548 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) )) scalar065_10)

theorem coefficient_0763_0763 :
    rowColumnCheck integerGrams directData pair0763 763 = true :=
  row_decoded_column integerGrams directData pair0763 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0763 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0763
    pair0763 12 37 12 37 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0763.permutations pair_query0763.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0763 pair0763 763 763 65 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0763 pair_query0763 holo_map065 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 37 37 0 0 12 37 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0841 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 12 37 65 2 1 1 28
    1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0841 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 37 12 65 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2491 ordered_query2491
    mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 12 12 0 0 37 12 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2516 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2491 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0763_0818 :
    rowColumnCheck integerGrams directData pair0763 818 = true :=
  row_decoded_column integerGrams directData pair0763 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0818 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0763 pair0818 12 37 13 38 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0763.permutations
    pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair0818 763 818 65 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 38 37 8 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0817 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    38 13 37 73 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0842 ordered_query0908 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 13 38 12 73 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2492
    ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 13 12 8 1 7 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0763_0872 :
    rowColumnCheck integerGrams directData pair0763 872 = true :=
  row_decoded_column integerGrams directData pair0763 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0872 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0763 pair0872 12 37 14 39 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0763.permutations
    pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair0872 763 872 65 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 39 37 136 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0818 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    39 14 37 201 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0843 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 39 12 201 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2493
    ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 14 12 136 1 7 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0763_0925 :
    rowColumnCheck integerGrams directData pair0763 925 = true :=
  row_decoded_column integerGrams directData pair0763 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair0925 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0763 pair0925 12 37 15 40 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0763.permutations
    pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair0925 763 925 65 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 40 37 128 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0819 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    40 15 37 193 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0844 ordered_query1042 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 40 12 193 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2494
    ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 15 12 128 1 7 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2519 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0763_1265 :
    rowColumnCheck integerGrams directData pair0763 1265 = true :=
  row_decoded_column integerGrams directData pair0763 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair1265 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0763 pair1265 12 37 22 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0763.permutations
    pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair1265 763 1265 65 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 44 37 2 1 6 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0826 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 44 22 37 67 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0848 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 44 12 67 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2501 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    44 22 12 2 1 7 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2523 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0296 (by decide +kernel) )) scalar063_03)

theorem coefficient_0763_1553 :
    rowColumnCheck integerGrams directData pair0763 1553 = true :=
  row_decoded_column integerGrams directData pair0763 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair1553 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0763 pair1553 12 37 29 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0763.permutations
    pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair1553 763 1553 65 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29 45 37 34 1 6 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0833 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 45 29 37 99 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0849 ordered_query1980 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 29 45 12 99 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2508 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    45 29 12 34 1 7 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2524 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0296 (by decide +kernel) )) scalar063_03)

theorem coefficient_0763_1792 :
    rowColumnCheck integerGrams directData pair0763 1792 = true :=
  row_decoded_column integerGrams directData pair0763 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair1792 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0763 pair1792 12 37 36 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0763.permutations
    pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair1792 763 1792 65 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36 46 37 32 1 6 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0840 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 46 36 37 97 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0850 ordered_query2449 First066Data.first066_mixed_map097
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 36 46 12 97 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2515 ordered_query3094 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 36 12 32 1 7 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0296 (by decide +kernel) )) scalar063_03)

theorem coefficient_0763_2084 :
    rowColumnCheck integerGrams directData pair0763 2084 = true :=
  row_decoded_column integerGrams directData pair0763 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair2084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0763 pair2084 12 37 47 63 0 0 0 0 0 pair_query0763.permutations pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0763 pair2084 763 2084 65 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0763 pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47
    63 37 81 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 47 37 16 1 6 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 63 12 16 1 30 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2526 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 47 12 81 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2542 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0763_2153 :
    rowColumnCheck integerGrams directData pair0763 2153 = true :=
  row_decoded_column integerGrams directData pair0763 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair2153 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0763 pair2153 12 37 51 62 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0763.permutations
    pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData pair0763 pair2153 763 2153 65 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0763
    pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 62 37 85 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0855 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 51 37 20 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0866 ordered_query3454
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 62 12 20 2 24 18 28 (-1) 1
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2530 ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 51 12 85 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
    ordered_query2541 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0763_2167 :
    rowColumnCheck integerGrams directData pair0763 2167 = true :=
  row_decoded_column integerGrams directData pair0763 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair2167 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0763
    pair2167 12 37 52 61 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0763.permutations pair_query2167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0763 pair2167 763 2167 65 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0763 pair_query2167 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 61 37 21 2 9 25 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0856 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 52 37 84 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0865 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 61 12 84 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2531
    ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 61 52 12 21 2 20 18
    28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2540 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0763_2177 :
    rowColumnCheck integerGrams directData pair0763 2177 = true :=
  row_decoded_column integerGrams directData pair0763 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0763 pair2177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0763 pair2177 12 37 53 57 0 0 0 0 0 pair_query0763.permutations pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0763 pair2177 763 2177 65 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0763 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    57 37 17 1 6 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 57 53 37 80 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0861 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 57 12 80 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2532 ordered_query3831
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 53 12 17 1 20 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2536 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )) scalar065_10)

theorem coefficient_0764_0109 :
    rowColumnCheck integerGrams directData pair0764 109 = true :=
  row_decoded_column integerGrams directData pair0764 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0109 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764
    pair0109 12 38 1 43 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0764.permutations pair_query0109.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0764 pair0109 764 109 73 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0109 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 43 38 72 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0805 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43 1 38 1 1 6 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0847 ordered_query0105 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 1 43 12 1 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2547
    ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 1 12 72 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0764_0362 :
    rowColumnCheck integerGrams directData pair0764 362 = true :=
  row_decoded_column integerGrams directData pair0764 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0362 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764 pair0362 12 38 5 42 0 0 0 0 0 pair_query0764.permutations pair_query0362.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0764 pair0362 764 362 73 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0362 holo_map073 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5
    42 38 76 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 5 38 5 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 5 42 12 5 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2551 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 5 12 76 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0347 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0764_0599 :
    rowColumnCheck integerGrams directData pair0764 599 = true :=
  row_decoded_column integerGrams directData pair0764 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0599 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764 pair0599 12 38 9 41 0 0 0 0 0 pair_query0764.permutations pair_query0599.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0764 pair0599 764 599 73 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0599 holo_map073 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9
    41 38 12 2 24 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 9 38 69 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 9 41 12 69 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2555 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 9 12 12 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0764_0764 :
    rowColumnCheck integerGrams directData pair0764 764 = true :=
  row_decoded_column integerGrams directData pair0764 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0764 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0764 pair0764 12 38 12 38 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0764.permutations
    pair_query0764.permutations (row_hnum_of_cached_queries integerGrams directData pair0764 pair0764 764 764 73 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0764
    pair_query0764 holo_map073 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 38 38 0 0 12 38 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0842 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 38 12 38 73 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0842 ordered_query0842 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 12 38 12 73 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2558 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    38 12 12 0 0 38 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2584 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2558 (by decide +kernel) )) scalar030_06)

theorem coefficient_0764_0817 :
    rowColumnCheck integerGrams directData pair0764 817 = true :=
  row_decoded_column integerGrams directData pair0764 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0817 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764
    pair0817 12 38 13 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0764.permutations pair_query0817.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0764 pair0817 764 817 73 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0817 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 37 38 8 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0817 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 13 38 65 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0841 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 13 37 12 65 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2559 ordered_query2491 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 13 12 8 1 17 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2583 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0764_0873 :
    rowColumnCheck integerGrams directData pair0764 873 = true :=
  row_decoded_column integerGrams directData pair0764 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0873 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764 pair0873 12 38 14 40 0 0 0 0 0 pair_query0764.permutations pair_query0873.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0764 pair0873 764 873 73 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0873 holo_map073 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 40
    38 136 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 40 14 38 193 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query0976 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 14 40 12 193 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2560 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 14 12 136 1 27 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0764_0924 :
    rowColumnCheck integerGrams directData pair0764 924 = true :=
  row_decoded_column integerGrams directData pair0764 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0924 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764 pair0924 12 38 15 39 0 0 0 0 0 pair_query0764.permutations pair_query0924.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0764 pair0924 764 924 73 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0924 holo_map073 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 39
    38 128 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 39 15 38 201 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query1043 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 39 12 201 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2561 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 15 12 128 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0764_2103 :
    rowColumnCheck integerGrams directData pair0764 2103 = true :=
  row_decoded_column integerGrams directData pair0764 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair2103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764 pair2103 12 38 48 63 0 0 0 0 0 pair_query0764.permutations pair_query2103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0764 pair2103 764 2103 73 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0764 pair_query2103 holo_map073 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 48
    63 38 89 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query4259 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 48 38 16 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 63 12 16 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 63 48 12 89 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2609 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0764_2178 :
    rowColumnCheck integerGrams directData pair0764 2178 = true :=
  row_decoded_column integerGrams directData pair0764 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair2178 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0764 pair2178 12 38 53 58 0 0 0 0 0 pair_query0764.permutations pair_query2178.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0764 pair2178 764 2178 73 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0764 pair_query2178 holo_map073 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    58 38 17 1 6 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 58 53 38 88 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query3589 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 53 58 12 88 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2599 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58 53 12 17 1 21 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2604 ordered_query3563
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) )) scalar065_10)

theorem coefficient_0765_0174 :
    rowColumnCheck integerGrams directData pair0765 174 = true :=
  row_decoded_column integerGrams directData pair0765 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0174 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765
    pair0174 12 39 2 43 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0765.permutations pair_query0174.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0765 pair0174 765 174 201 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0174 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 43 39 200 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0806 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43 2 39 1 1 6 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0847 ordered_query0173 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 43 12 1 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2615
    ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 2 12 200 2 5 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0765_0423 :
    rowColumnCheck integerGrams directData pair0765 423 = true :=
  row_decoded_column integerGrams directData pair0765 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0423 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765 pair0423 12 39 6 42 0 0 0 0 0 pair_query0765.permutations pair_query0423.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0765 pair0423 765 423 201 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0423 holo_map201 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6
    42 39 204 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 6 39 5 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 6 42 12 5 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2619 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 6 12 204 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0414 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0765_0656 :
    rowColumnCheck integerGrams directData pair0765 656 = true :=
  row_decoded_column integerGrams directData pair0765 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0656 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765 pair0656 12 39 10 41 0 0 0 0 0 pair_query0765.permutations pair_query0656.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0765 pair0656 765 656 201 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0656 holo_map201 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 41 39 140 2 24 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 10 39 69 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 10 41 12 69 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2623 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 10 12 140 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0682 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0765_0765 :
    rowColumnCheck integerGrams directData pair0765 765 = true :=
  row_decoded_column integerGrams directData pair0765 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0765 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0765 pair0765 12 39 12 39 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0765.permutations
    pair_query0765.permutations (row_hnum_of_cached_queries integerGrams directData pair0765 pair0765 765 765 201 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0765
    pair_query0765 holo_map201 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 39 39 0 0 12 39 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0843 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 39 12 39 201 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0843 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 12 39 12 201 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2625 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    39 12 12 0 0 39 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2652 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2625 (by decide +kernel) )) scalar030_06)

theorem coefficient_0765_0820 :
    rowColumnCheck integerGrams directData pair0765 820 = true :=
  row_decoded_column integerGrams directData pair0765 pair0820 820 pair_query0820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0820 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765 pair0820 12 39 13 40 0 0 0 0 0 pair_query0765.permutations pair_query0820.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0765 pair0820 765 820 201 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0820 holo_map201 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 40 39 8 1 3 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 40 13 39 193 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query0910 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 13 40 12 193 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2626 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 13 12 8 1 27 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0765_0870 :
    rowColumnCheck integerGrams directData pair0765 870 = true :=
  row_decoded_column integerGrams directData pair0765 pair0870 870 pair_query0870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0870 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765
    pair0870 12 39 14 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0765.permutations pair_query0870.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0765 pair0870 765 870 201 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0870 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 37 39 136 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0818 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 14 39 65 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0841 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 14 37 12 65 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2627 ordered_query2491 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 14 12 136 1 17 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2650 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0765_0923 :
    rowColumnCheck integerGrams directData pair0765 923 = true :=
  row_decoded_column integerGrams directData pair0765 pair0923 923 pair_query0923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0923 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765 pair0923 12 39 15 38 0 0 0 0 0 pair_query0765.permutations pair_query0923.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0765 pair0923 765 923 201 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0923 holo_map201 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    15 38 39 128 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 38 15 39 73 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query1044 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 15 38 12 73 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2628 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 15 12 128 1 27 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0765_2121 :
    rowColumnCheck integerGrams directData pair0765 2121 = true :=
  row_decoded_column integerGrams directData pair0765 pair2121 2121 pair_query2121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair2121 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765 pair2121 12 39 49 63 0 0 0 0 0 pair_query0765.permutations pair_query2121.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0765 pair2121 765 2121 201 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0765 pair_query2121 holo_map201 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49
    63 39 217 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 49 39 16 1 6 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 63 12 16 1 32 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 63 49 12 217 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2676 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0765_2179 :
    rowColumnCheck integerGrams directData pair0765 2179 = true :=
  row_decoded_column integerGrams directData pair0765 pair2179 2179 pair_query2179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair2179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0765 pair2179 12 39 53 59 0 0 0 0 0 pair_query0765.permutations pair_query2179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0765 pair2179 765 2179 201 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0765 pair_query2179 holo_map201 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    59 39 17 1 6 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 53 39 216 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 59 12 216 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2666 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59 53 12 17 1 22 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2672 ordered_query3563
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )) scalar065_10)

theorem coefficient_0766_0238 :
    rowColumnCheck integerGrams directData pair0766 238 = true :=
  row_decoded_column integerGrams directData pair0766 pair0238 238 pair_query0238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0238 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766
    pair0238 12 40 3 43 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0766.permutations pair_query0238.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0766 pair0238 766 238 193 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0238 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 43 40 192 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0807 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43 3 40 1 1 6 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0847 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 43 12 1 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2683
    ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 3 12 192 2 5 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0766_0483 :
    rowColumnCheck integerGrams directData pair0766 483 = true :=
  row_decoded_column integerGrams directData pair0766 pair0483 483 pair_query0483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0483 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766 pair0483 12 40 7 42 0 0 0 0 0 pair_query0766.permutations pair_query0483.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0766 pair0483 766 483 193 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0483 holo_map193 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7
    42 40 196 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 7 40 5 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 42 12 5 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2687 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 7 12 196 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0481 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0766_0712 :
    rowColumnCheck integerGrams directData pair0766 712 = true :=
  row_decoded_column integerGrams directData pair0766 pair0712 712 pair_query0712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0712 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766 pair0712 12 40 11 41 0 0 0 0 0 pair_query0766.permutations pair_query0712.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0766 pair0712 766 712 193 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0712 holo_map193 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 41 40 132 2 24 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 11 40 69 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 41 12 69 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2691 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 11 12 132 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0749 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0766_0766 :
    rowColumnCheck integerGrams directData pair0766 766 = true :=
  row_decoded_column integerGrams directData pair0766 pair0766 766 pair_query0766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0766 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0766 pair0766 12 40 12 40 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0766.permutations
    pair_query0766.permutations (row_hnum_of_cached_queries integerGrams directData pair0766 pair0766 766 766 193 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0766
    pair_query0766 holo_map193 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 40 40 0 0 12 40 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0844 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 40 12 40 193 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0844 ordered_query0844 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 12 40 12 193 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2692 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    40 12 12 0 0 40 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2720 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2692 (by decide +kernel) )) scalar030_06)

theorem coefficient_0766_0819 :
    rowColumnCheck integerGrams directData pair0766 819 = true :=
  row_decoded_column integerGrams directData pair0766 pair0819 819 pair_query0819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766 pair0819 12 40 13 39 0 0 0 0 0 pair_query0766.permutations pair_query0819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0766 pair0819 766 819 193 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0819 holo_map193 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 39 40 8 1 3 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 39 13 40 201 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query0911 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 13 39 12 201 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2693 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 13 12 8 1 37 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0766_0871 :
    rowColumnCheck integerGrams directData pair0766 871 = true :=
  row_decoded_column integerGrams directData pair0766 pair0871 871 pair_query0871.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0871 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766 pair0871 12 40 14 38 0 0 0 0 0 pair_query0766.permutations pair_query0871.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0766 pair0871 766 871 193 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0871 holo_map193 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    14 38 40 136 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 38 14 40 73 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query0978 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 14 38 12 73 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2694 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 14 12 136 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0766_0922 :
    rowColumnCheck integerGrams directData pair0766 922 = true :=
  row_decoded_column integerGrams directData pair0766 pair0922 922 pair_query0922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0922 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766
    pair0922 12 40 15 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0766.permutations pair_query0922.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0766 pair0922 766 922 193 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0922 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 37 40 128 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0819 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 15 40 65 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0841 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 15 37 12 65 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2695 ordered_query2491 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 15 12 128 1 17 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2717 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0766_2138 :
    rowColumnCheck integerGrams directData pair0766 2138 = true :=
  row_decoded_column integerGrams directData pair0766 pair2138 2138 pair_query2138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair2138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766 pair2138 12 40 50 63 0 0 0 0 0 pair_query0766.permutations pair_query2138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0766 pair2138 766 2138 193 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0766 pair_query2138 holo_map193 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 50
    63 40 209 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query4261 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 50 40 16 1 6 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 63 12 16 1 33 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 63 50 12 209 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2743 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0766_2180 :
    rowColumnCheck integerGrams directData pair0766 2180 = true :=
  row_decoded_column integerGrams directData pair0766 pair2180 2180 pair_query2180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair2180 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0766 pair2180 12 40 53 60 0 0 0 0 0 pair_query0766.permutations pair_query2180.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0766 pair2180 766 2180 193 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0766 pair_query2180 holo_map193 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    60 40 17 1 6 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 53 40 208 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query3591 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 53 60 12 208 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2733 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 53 12 17 1 23 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2740 ordered_query3563
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_0042 :
    rowColumnCheck integerGrams directData pair0767 42 = true :=
  row_decoded_column integerGrams directData pair0767 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair0042 12 41 0 42 0 0 0 0 0 pair_query0767.permutations pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair0042 767 42 69 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0
    42 41 64 1 10 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 0 41 5 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 42 12 5 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2747 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 0 12 64 1 37 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0012 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_0301 :
    rowColumnCheck integerGrams directData pair0767 301 = true :=
  row_decoded_column integerGrams directData pair0767 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0301 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0767 pair0301 12 41 4 43 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0767.permutations
    pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData pair0767 pair0301 767 301 69 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0767 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 43 41 68 1 30 37 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0808 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 43 4 41 1 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0847 ordered_query0309 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 43 12 1 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2751 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 43 4 12 68 1 27 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2790 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1100 (by decide +kernel) )) scalar030_02)

theorem coefficient_0767_0537 :
    rowColumnCheck integerGrams directData pair0767 537 = true :=
  row_decoded_column integerGrams directData pair0767 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0537 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair0537 12 41 8 37 0 0 0 0 0 pair_query0767.permutations pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair0537 767 537 69 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8
    37 41 4 1 30 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1207 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 37 8 41 65 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 37 12 65 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2755 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 8 12 4 1 17 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0548 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_0596 :
    rowColumnCheck integerGrams directData pair0767 596 = true :=
  row_decoded_column integerGrams directData pair0767 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0596 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair0596 12 41 9 38 0 0 0 0 0 pair_query0767.permutations pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair0596 767 596 69 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9
    38 41 12 2 24 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 38 9 41 73 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query0644 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 9 38 12 73 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2756 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 9 12 12 2 14 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_0654 :
    rowColumnCheck integerGrams directData pair0767 654 = true :=
  row_decoded_column integerGrams directData pair0767 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0654 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair0654 12 41 10 39 0 0 0 0 0 pair_query0767.permutations pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair0654 767 654 69 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 39 41 140 2 24 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 39 10 41 201 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query0711 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 39 12 201 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2757 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 10 12 140 2 14 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0682 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_0711 :
    rowColumnCheck integerGrams directData pair0767 711 = true :=
  row_decoded_column integerGrams directData pair0767 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0711 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair0711 12 41 11 40 0 0 0 0 0 pair_query0767.permutations pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair0711 767 711 69 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 40 41 132 2 24 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 40 11 41 193 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query0778 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 11 40 12 193 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2758 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 11 12 132 2 14 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0749 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_0767 :
    rowColumnCheck integerGrams directData pair0767 767 = true :=
  row_decoded_column integerGrams directData pair0767 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair0767 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0767 pair0767 12 41 12 41 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0767.permutations
    pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData pair0767 pair0767 767 767 69 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0767
    pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 41 41 0 0 12 41 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0845 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 41 12 41 69 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0845 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 41 12 69 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2759 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    41 12 12 0 0 41 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2788 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2759 (by decide +kernel) )) scalar047_03)

theorem coefficient_0767_1220 :
    rowColumnCheck integerGrams directData pair0767 1220 = true :=
  row_decoded_column integerGrams directData pair0767 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair1220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair1220 12 41 21 44 0 0 0 0 0 pair_query0767.permutations pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair1220 767 1220 69 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    21 44 41 6 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 44 21 41 67 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query1448 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 21 44 12 67 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2768 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 21 12 6 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2791 ordered_query1419 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_1515 :
    rowColumnCheck integerGrams directData pair0767 1515 = true :=
  row_decoded_column integerGrams directData pair0767 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair1515 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair1515 12 41 28 45 0 0 0 0 0 pair_query0767.permutations pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair1515 767 1515 69 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    28 45 41 38 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 45 28 41 99 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query1917 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 28 45 12 99 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2775 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 28 12 38 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2792 ordered_query1888 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_1761 :
    rowColumnCheck integerGrams directData pair0767 1761 = true :=
  row_decoded_column integerGrams directData pair0767 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair1761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair1761 12 41 35 46 0 0 0 0 0 pair_query0767.permutations pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair1761 767 1761 69 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    35 46 41 36 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 46 35 41 97 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0850 ordered_query2386 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 35 46 12 97 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2782 ordered_query3094
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 35 12 36 2 5 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2793 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_2083 :
    rowColumnCheck integerGrams directData pair0767 2083 = true :=
  row_decoded_column integerGrams directData pair0767 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair2083 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767
    pair2083 12 41 47 62 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0767.permutations pair_query2083.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0767 pair2083 767 2083 69 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0767 pair_query2083 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 62 41 81 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0851 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 47 41 20 2 9 20 28 1
    (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0866 ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 47 62 12 20 2 25 18 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2794
    ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62 47 12 81 2 23 10
    28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2809 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0767_2154 :
    rowColumnCheck integerGrams directData pair0767 2154 = true :=
  row_decoded_column integerGrams directData pair0767 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair2154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair2154 12 41 51 63 0 0 0 0 0 pair_query0767.permutations pair_query2154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair2154 767 2154 69 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query2154 holo_map069 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 51 63 41 85 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 51 41 16 1 6 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 63 12 16 1 34 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 63 51 12 85 2 22 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2810 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0767_2163 :
    rowColumnCheck integerGrams directData pair0767 2163 = true :=
  row_decoded_column integerGrams directData pair0767 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair2163 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0767 pair2163 12 41 52 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0767.permutations
    pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData pair0767 pair2163 767 2163 69 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0767
    pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 57 41 21 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0856 ordered_query3860 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    57 52 41 80 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0861 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 57 12 80 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2799 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 57 52 12 21 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2804 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0767_2181 :
    rowColumnCheck integerGrams directData pair0767 2181 = true :=
  row_decoded_column integerGrams directData pair0767 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0767 pair2181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0767 pair2181 12 41 53 61 0 0 0 0 0 pair_query0767.permutations pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0767 pair2181 767 2181 69 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0767 pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 53 61 41 17 1 6 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 53 41 84 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query3592 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 61 12 84 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2800 ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61
    53 12 17 1 24 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2808 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) ))
    scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
