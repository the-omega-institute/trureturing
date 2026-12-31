/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch001.coefficient_0264_0264
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0264_0264 :
    rowColumnCheck integerGrams directData pair0264 264 = true :=
  row_decoded_column integerGrams directData pair0264 pair0264 264 pair_query0264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0264 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0264 pair0264 4 6 4 6 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0264.permutations
    pair_query0264.permutations (row_hnum_of_cached_queries integerGrams directData pair0264 pair0264 264 264 136 1 1 1 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0264
    pair_query0264 holo_map136 holo_dim1 holo_nums1 entry_holo1_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 6 6 0 0 4 6 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0274 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 6 4 6 136 1 1 1 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 6 4 136 1 11 11 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0406 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    6 4 4 0 0 6 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0408 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0406 (by decide +kernel) )) scalar057_06)

theorem coefficient_0264_0327 :
    rowColumnCheck integerGrams directData pair0264 327 = true :=
  row_decoded_column integerGrams directData pair0264 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0327 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair0327 4 6 5 7 0 0 0 0 0 pair_query0264.permutations pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair0327 264 327 136 1 1 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    5 7 6 8 1 1 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 7 5 6 128 1 1 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0071 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 5 7 4 128 1 21 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0851 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 5 4 8 1 21 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0851 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_0510 :
    rowColumnCheck integerGrams directData pair0264 510 = true :=
  row_decoded_column integerGrams directData pair0264 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0510 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0264 pair0510 4 6 8 10 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0264.permutations
    pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData pair0264 pair0510 264 510 136 1 1 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0264
    pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 10 6 64 1 30 22 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 10 8 6 200 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0278 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 10 4 200 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0410 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 10 8 4 64 1 32 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0412 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1300 (by decide +kernel) )) scalar057_01)

theorem coefficient_0264_0569 :
    rowColumnCheck integerGrams directData pair0264 569 = true :=
  row_decoded_column integerGrams directData pair0264 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0569 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair0569 4 6 9 11 0 0 0 0 0 pair_query0264.permutations pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair0569 264 569 136 1 1 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    9 11 6 72 2 24 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 11 9 6 192 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 11 4 192 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 9 4 72 2 26 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0607
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_0740 :
    rowColumnCheck integerGrams directData pair0264 740 = true :=
  row_decoded_column integerGrams directData pair0264 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0740 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0264 pair0740 4 6 12 14 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0264.permutations
    pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData pair0264 pair0740 264 740 136 1 1 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0264
    pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 14 6 68 1 20 32 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 14 12 6 204 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0282 ordered_query0810 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 14 4 204 2 21 25 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0414 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 14 12 4 68 1 22 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0416 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0910 (by decide +kernel) )) scalar057_01)

theorem coefficient_0264_0795 :
    rowColumnCheck integerGrams directData pair0264 795 = true :=
  row_decoded_column integerGrams directData pair0264 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0795 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair0795 4 6 13 15 0 0 0 0 0 pair_query0264.permutations pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair0795 264 795 136 1 1 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    13 15 6 76 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 13 6 196 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 15 4 196 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 13 4 76 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0875
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_0954 :
    rowColumnCheck integerGrams directData pair0264 954 = true :=
  row_decoded_column integerGrams directData pair0264 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair0954 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264
    pair0954 4 6 16 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0264.permutations pair_query0954.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0264 pair0954 264 954 136 1 1 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0264 pair_query0954 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 18 6 6 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 18 16 6 142 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0286 ordered_query1078 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 16 18 4 142 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0418 ordered_query1210 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 16 4 6 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0420 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0264_1005 :
    rowColumnCheck integerGrams directData pair0264 1005 = true :=
  row_decoded_column integerGrams directData pair0264 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair1005 4 6 17 19 0 0 0 0 0 pair_query0264.permutations pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair1005 264 1005 136 1 1 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 19 6 14 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 19 17 6 134 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 19 4 134 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0419 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 17 4 14 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0421 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_1290 :
    rowColumnCheck integerGrams directData pair0264 1290 = true :=
  row_decoded_column integerGrams directData pair0264 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1290 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264
    pair1290 4 6 23 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0264.permutations pair_query1290.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0264 pair1290 264 1290 136 1 1 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1290 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 25 6 38 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 25 23 6 174 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0293 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 23 25 4 174 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0425 ordered_query1679 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 23 4 38 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0427 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0264_1334 :
    rowColumnCheck integerGrams directData pair0264 1334 = true :=
  row_decoded_column integerGrams directData pair0264 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair1334 4 6 24 26 0 0 0 0 0 pair_query0264.permutations pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair1334 264 1334 136 1 1 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    24 26 6 46 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 26 24 6 166 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 24 26 4 166 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0426 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 24 4 46 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0428 ordered_query1612 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_1577 :
    rowColumnCheck integerGrams directData pair0264 1577 = true :=
  row_decoded_column integerGrams directData pair0264 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1577 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264
    pair1577 4 6 30 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0264.permutations pair_query1577.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0264 pair1577 264 1577 136 1 1 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1577 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 32 6 36 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 32
    30 6 172 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0300 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 30 32 4 172 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0432 ordered_query2148
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 30 4 36 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0434 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0264_1614 :
    rowColumnCheck integerGrams directData pair0264 1614 = true :=
  row_decoded_column integerGrams directData pair0264 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1614 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair1614 4 6 31 33 0 0 0 0 0 pair_query0264.permutations pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair1614 264 1614 136 1 1 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    31 33 6 44 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 31 6 164 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 31 33 4 164 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0433 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 33 31 4 44 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0435 ordered_query2081 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_1815 :
    rowColumnCheck integerGrams directData pair0264 1815 = true :=
  row_decoded_column integerGrams directData pair0264 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1815 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264
    pair1815 4 6 37 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0264.permutations pair_query1815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0264 pair1815 264 1815 136 1 1 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1815 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 39 6 5 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 39 37 6 141 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0307 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 37 39 4 141 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0439 ordered_query2617 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 37 4 5 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0441 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0264_1845 :
    rowColumnCheck integerGrams directData pair0264 1845 = true :=
  row_decoded_column integerGrams directData pair0264 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair1845 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair1845 4 6 38 40 0 0 0 0 0 pair_query0264.permutations pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair1845 264 1845 136 1 1 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 40 6 13 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 40 38 6 133 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 40 4 133 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0440 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 38 4 13 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0442 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_2070 :
    rowColumnCheck integerGrams directData pair0264 2070 = true :=
  row_decoded_column integerGrams directData pair0264 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2070 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264
    pair2070 4 6 47 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0264.permutations pair_query2070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0264 pair2070 264 2070 136 1 1 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2070 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 49 6 21 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0315 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 49 47 6 157 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0317 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 47 49 4 157 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0449 ordered_query3287 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49 47 4 21 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0451 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0264_2090 :
    rowColumnCheck integerGrams directData pair0264 2090 = true :=
  row_decoded_column integerGrams directData pair0264 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair2090 4 6 48 50 0 0 0 0 0 pair_query0264.permutations pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair2090 264 2090 136 1 1 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    48 50 6 29 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 50 48 6 149 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 50 4 149 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0450 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 48 4 29 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0452 ordered_query3220 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0264_2225 :
    rowColumnCheck integerGrams directData pair0264 2225 = true :=
  row_decoded_column integerGrams directData pair0264 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2225 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264
    pair2225 4 6 57 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0264.permutations pair_query2225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0264 pair2225 264 2225 136 1 1 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2225 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 59 6 20 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0325 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 59
    57 6 156 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0327 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 57 59 4 156 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0459 ordered_query3957
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 57 4 20 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0461 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0264_2235 :
    rowColumnCheck integerGrams directData pair0264 2235 = true :=
  row_decoded_column integerGrams directData pair0264 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0264 pair2235 4 6 58 60 0 0 0 0 0 pair_query0264.permutations pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0264 pair2235 264 2235 136 1 1 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    58 60 6 28 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 58 6 148 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 60 4 148 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0460 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 58 4 28 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0462 ordered_query3890 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_0003 :
    rowColumnCheck integerGrams directData pair0265 3 = true :=
  row_decoded_column integerGrams directData pair0265 pair0003 3 pair_query0003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0003 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0265 pair0003 4 7 0 3 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0265.permutations
    pair_query0003.permutations (row_hnum_of_cached_queries integerGrams directData pair0265 pair0003 265 3 128 1 1 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0265
    pair_query0003 holo_map128 holo_dim1 holo_nums1 entry_holo1_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 3 7 4 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    3 0 7 132 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0271 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 3 4 132 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0469
    ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 0 4 4 1 13 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0472 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0265_0068 :
    rowColumnCheck integerGrams directData pair0265 68 = true :=
  row_decoded_column integerGrams directData pair0265 pair0068 68 pair_query0068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair0068 4 7 1 2 0 0 0 0 0 pair_query0265.permutations pair_query0068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair0068 265 68 128 1 1 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0068 holo_map128 holo_dim1 holo_nums1 entry_holo1_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1
    2 7 12 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 2 1 7 140 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 1 2 4 140 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2 1 4 12 2 19 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_0265 :
    rowColumnCheck integerGrams directData pair0265 265 = true :=
  row_decoded_column integerGrams directData pair0265 pair0265 265 pair_query0265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0265 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0265 pair0265 4 7 4 7 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0265.permutations
    pair_query0265.permutations (row_hnum_of_cached_queries integerGrams directData pair0265 pair0265 265 265 128 1 1 1 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0265
    pair_query0265 holo_map128 holo_dim1 holo_nums1 entry_holo1_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 7 7 0 0 4 7 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0275 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 7 4 7 128 1 1 1 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 7 4 128 1 11 11 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0473 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    7 4 4 0 0 7 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0476 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0473 (by decide +kernel) )) scalar057_06)

theorem coefficient_0265_0326 :
    rowColumnCheck integerGrams directData pair0265 326 = true :=
  row_decoded_column integerGrams directData pair0265 pair0326 326 pair_query0326.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0326 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair0326 4 7 5 6 0 0 0 0 0 pair_query0265.permutations pair_query0326.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair0326 265 326 128 1 1 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0326 holo_map128 holo_dim1 holo_nums1 entry_holo1_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    5 6 7 8 1 1 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0061 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 6 5 7 136 1 1 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0061 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 5 6 4 136 1 31 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 5 4 8 1 31 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1251 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_0511 :
    rowColumnCheck integerGrams directData pair0265 511 = true :=
  row_decoded_column integerGrams directData pair0265 pair0511 511 pair_query0511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0511 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0265 pair0511 4 7 8 11 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0265.permutations
    pair_query0511.permutations (row_hnum_of_cached_queries integerGrams directData pair0265 pair0511 265 511 128 1 1 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0265
    pair_query0511 holo_map128 holo_dim1 holo_nums1 entry_holo1_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 11 7 64 1 30 23 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 11 8 7 192 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0279 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 11 4 192 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0477 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 11 8 4 64 1 33 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0480 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340 (by decide +kernel) )) scalar057_01)

theorem coefficient_0265_0568 :
    rowColumnCheck integerGrams directData pair0265 568 = true :=
  row_decoded_column integerGrams directData pair0265 pair0568 568 pair_query0568.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0568 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair0568 4 7 9 10 0 0 0 0 0 pair_query0265.permutations pair_query0568.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair0568 265 568 128 1 1 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0568 holo_map128 holo_dim1 holo_nums1 entry_holo1_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    9 10 7 72 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 10 9 7 200 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 10 4 200 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0478 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 9 4 72 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0479 ordered_query0607
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_0741 :
    rowColumnCheck integerGrams directData pair0265 741 = true :=
  row_decoded_column integerGrams directData pair0265 pair0741 741 pair_query0741.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0741 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0265 pair0741 4 7 12 15 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0265.permutations
    pair_query0741.permutations (row_hnum_of_cached_queries integerGrams directData pair0265 pair0741 265 741 128 1 1 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0265
    pair_query0741 holo_map128 holo_dim1 holo_nums1 entry_holo1_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 15 7 68 1 20 33 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 12 7 196 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0283 ordered_query0811 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 15 4 196 2 21 25 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0481 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 15 12 4 68 1 23 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0484 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950 (by decide +kernel) )) scalar057_01)

theorem coefficient_0265_0794 :
    rowColumnCheck integerGrams directData pair0265 794 = true :=
  row_decoded_column integerGrams directData pair0265 pair0794 794 pair_query0794.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0794 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair0794 4 7 13 14 0 0 0 0 0 pair_query0265.permutations pair_query0794.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair0794 265 794 128 1 1 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0794 holo_map128 holo_dim1 holo_nums1 entry_holo1_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    13 14 7 76 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 14 13 7 204 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 14 4 204 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 13 4 76 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0875
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_0955 :
    rowColumnCheck integerGrams directData pair0265 955 = true :=
  row_decoded_column integerGrams directData pair0265 pair0955 955 pair_query0955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0955 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265
    pair0955 4 7 16 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0265.permutations pair_query0955.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0265 pair0955 265 955 128 1 1 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0955 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 19 7 6 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 19 16 7 134 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 16 19 4 134 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1277 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 16 4 6 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0488 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0265_1004 :
    rowColumnCheck integerGrams directData pair0265 1004 = true :=
  row_decoded_column integerGrams directData pair0265 pair1004 1004 pair_query1004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair1004 4 7 17 18 0 0 0 0 0 pair_query0265.permutations pair_query1004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair1004 265 1004 128 1 1 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1004 holo_map128 holo_dim1 holo_nums1 entry_holo1_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 18 7 14 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 18 17 7 142 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 18 4 142 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0486 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 17 4 14 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0487 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_1291 :
    rowColumnCheck integerGrams directData pair0265 1291 = true :=
  row_decoded_column integerGrams directData pair0265 pair1291 1291 pair_query1291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1291 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265
    pair1291 4 7 23 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0265.permutations pair_query1291.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0265 pair1291 265 1291 128 1 1 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1291 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 26 7 38 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 26 23 7 166 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 23 26 4 166 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1746 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 23 4 38 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0495 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0265_1333 :
    rowColumnCheck integerGrams directData pair0265 1333 = true :=
  row_decoded_column integerGrams directData pair0265 pair1333 1333 pair_query1333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair1333 4 7 24 25 0 0 0 0 0 pair_query0265.permutations pair_query1333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair1333 265 1333 128 1 1 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1333 holo_map128 holo_dim1 holo_nums1 entry_holo1_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    24 25 7 46 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 25 24 7 174 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 25 4 174 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0493 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 24 4 46 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0494 ordered_query1612 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_1578 :
    rowColumnCheck integerGrams directData pair0265 1578 = true :=
  row_decoded_column integerGrams directData pair0265 pair1578 1578 pair_query1578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1578 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265
    pair1578 4 7 30 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0265.permutations pair_query1578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0265 pair1578 265 1578 128 1 1 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1578 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 33 7 36 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 33
    30 7 164 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0301 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 30 33 4 164 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0499 ordered_query2215
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 30 4 36 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0502 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0265_1613 :
    rowColumnCheck integerGrams directData pair0265 1613 = true :=
  row_decoded_column integerGrams directData pair0265 pair1613 1613 pair_query1613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1613 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair1613 4 7 31 32 0 0 0 0 0 pair_query0265.permutations pair_query1613.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair1613 265 1613 128 1 1 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1613 holo_map128 holo_dim1 holo_nums1 entry_holo1_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    31 32 7 44 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 31 7 172 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 32 4 172 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0500 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 31 4 44 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0501 ordered_query2081 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_1816 :
    rowColumnCheck integerGrams directData pair0265 1816 = true :=
  row_decoded_column integerGrams directData pair0265 pair1816 1816 pair_query1816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1816 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265
    pair1816 4 7 37 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0265.permutations pair_query1816.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0265 pair1816 265 1816 128 1 1 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1816 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 40 7 5 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 40 37 7 133 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0308 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 37 40 4 133 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0506 ordered_query2684 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 37 4 5 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0509 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0265_1844 :
    rowColumnCheck integerGrams directData pair0265 1844 = true :=
  row_decoded_column integerGrams directData pair0265 pair1844 1844 pair_query1844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1844 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair1844 4 7 38 39 0 0 0 0 0 pair_query0265.permutations pair_query1844.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair1844 265 1844 128 1 1 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1844 holo_map128 holo_dim1 holo_nums1 entry_holo1_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 39 7 13 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 39 38 7 141 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 39 4 141 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0507 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 38 4 13 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0508 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_2071 :
    rowColumnCheck integerGrams directData pair0265 2071 = true :=
  row_decoded_column integerGrams directData pair0265 pair2071 2071 pair_query2071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2071 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265
    pair2071 4 7 47 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0265.permutations pair_query2071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0265 pair2071 265 2071 128 1 1 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2071 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 50 7 21 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0315 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 50 47 7 149 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0318 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 47 50 4 149 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0516 ordered_query3354 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 47 4 21 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0519 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0265_2089 :
    rowColumnCheck integerGrams directData pair0265 2089 = true :=
  row_decoded_column integerGrams directData pair0265 pair2089 2089 pair_query2089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair2089 4 7 48 49 0 0 0 0 0 pair_query0265.permutations pair_query2089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair2089 265 2089 128 1 1 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2089 holo_map128 holo_dim1 holo_nums1 entry_holo1_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    48 49 7 29 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 49 48 7 157 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 48 49 4 157 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0517 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 48 4 29 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0518 ordered_query3220 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0265_2226 :
    rowColumnCheck integerGrams directData pair0265 2226 = true :=
  row_decoded_column integerGrams directData pair0265 pair2226 2226 pair_query2226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2226 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265
    pair2226 4 7 57 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0265.permutations pair_query2226.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0265 pair2226 265 2226 128 1 1 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2226 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 60 7 20 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0325 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 60
    57 7 148 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0328 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 57 60 4 148 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0526 ordered_query4024
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 57 4 20 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0529 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0265_2234 :
    rowColumnCheck integerGrams directData pair0265 2234 = true :=
  row_decoded_column integerGrams directData pair0265 pair2234 2234 pair_query2234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0265 pair2234 4 7 58 59 0 0 0 0 0 pair_query0265.permutations pair_query2234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0265 pair2234 265 2234 128 1 1 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2234 holo_map128 holo_dim1 holo_nums1 entry_holo1_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    58 59 7 28 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 58 7 156 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 58 59 4 156 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0527 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 58 4 28 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0528 ordered_query3890 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_0012 :
    rowColumnCheck integerGrams directData pair0266 12 = true :=
  row_decoded_column integerGrams directData pair0266 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair0012 4 8 0 12 0 0 0 0 0 pair_query0266.permutations pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair0012 266 12 64 1 10 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    12 8 4 1 10 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0430 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 12 0 8 68 1 20 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0800 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 0 12 4 68 1 10 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 0 4 4 1 20 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0800 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_0079 :
    rowColumnCheck integerGrams directData pair0266 79 = true :=
  row_decoded_column integerGrams directData pair0266 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair0079 4 8 1 13 0 0 0 0 0 pair_query0266.permutations pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair0079 266 79 64 1 10 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1
    13 8 12 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 13 1 8 76 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 1 13 4 76 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13 1 4 12 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_0145 :
    rowColumnCheck integerGrams directData pair0266 145 = true :=
  row_decoded_column integerGrams directData pair0266 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair0145 4 8 2 14 0 0 0 0 0 pair_query0266.permutations pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair0145 266 145 64 1 10 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2
    14 8 140 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 14 2 8 204 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 14 4 204 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14 2 4 140 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0138 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_0210 :
    rowColumnCheck integerGrams directData pair0266 210 = true :=
  row_decoded_column integerGrams directData pair0266 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair0210 4 8 3 15 0 0 0 0 0 pair_query0266.permutations pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair0210 266 210 64 1 10 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3
    15 8 132 2 10 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0271 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 3 8 196 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 15 4 196 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0539 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15 3 4 132 2 20 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0205 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_0266 :
    rowColumnCheck integerGrams directData pair0266 266 = true :=
  row_decoded_column integerGrams directData pair0266 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0266 23865452385123749400000000000 16 4 (34602567905933968974342489180 +
    (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266
    pair0266 4 8 4 8 34602567905933968974342489180 38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080 pair_query0266.permutations pair_query0266.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0266 pair0266 266 266 64 1 10 10 20 (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0266 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 8 8 0 0 4 8 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
    ordered_query0272 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 4
    8 64 1 30 30 40 (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 8 4 64 1 20 20 40 (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query0540
    ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0820 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 4 4 0 0 8 4 67 1 1
    38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0 ordered_query0544 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0540 (by decide +kernel) )) scalar047_04)

theorem coefficient_0266_0329 :
    rowColumnCheck integerGrams directData pair0266 329 = true :=
  row_decoded_column integerGrams directData pair0266 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0329 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair0329 4 8 5 9 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair0329 266 329 64 1 10 11 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 9 8 8 1 1 12 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0273 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 9 5 8 72 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0277 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 9 4 72 2 20 21 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0541 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 9 5 4 8 1 2 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0545 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0091 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_0391 :
    rowColumnCheck integerGrams directData pair0266 391 = true :=
  row_decoded_column integerGrams directData pair0266 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0391 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair0391 4 8 6 10 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair0391 266 391 64 1 10 12 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 10 8 136 1 1 12 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0274 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 10 6 8 200 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0278 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 10 4 200 2 20 21 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0542 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 10 6 4 136 1 2 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0546 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0091 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_0452 :
    rowColumnCheck integerGrams directData pair0266 452 = true :=
  row_decoded_column integerGrams directData pair0266 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0452 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair0452 4 8 7 11 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair0452 266 452 64 1 10 13 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 11 8 128 1 1 12 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0275 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 11 7 8 192 2 24 25 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0279 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 11 4 192 2 20 21 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0543 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 11 7 4 128 1 2 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0547 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0091 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_0958 :
    rowColumnCheck integerGrams directData pair0266 958 = true :=
  row_decoded_column integerGrams directData pair0266 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair0958 4 8 16 22 0 0 0 0 0 pair_query0266.permutations pair_query0958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair0958 266 958 64 1 10 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0958 holo_map064 holo_dim1 holo_nums1 entry_holo1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 22 8 6 2 1 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 16 8 70 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 22 4 70 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 16 4 6 2 8 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_1151 :
    rowColumnCheck integerGrams directData pair0266 1151 = true :=
  row_decoded_column integerGrams directData pair0266 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1151 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair1151 4 8 20 21 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair1151 266 1151 64 1 10 14 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 21 8 2 1 4 15 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0288 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 20 8 66 2 9 19 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0289 ordered_query1348 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20 21 4 66 2 8 18 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0556 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 21 20 4 2 1 5 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0557 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0214 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_1294 :
    rowColumnCheck integerGrams directData pair0266 1294 = true :=
  row_decoded_column integerGrams directData pair0266 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair1294 4 8 23 29 0 0 0 0 0 pair_query0266.permutations pair_query1294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair1294 266 1294 64 1 10 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1294 holo_map064 holo_dim1 holo_nums1 entry_holo1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    23 29 8 38 2 1 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 23 8 102 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 29 4 102 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29 23 4 38 2 8 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query1545 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_1459 :
    rowColumnCheck integerGrams directData pair0266 1459 = true :=
  row_decoded_column integerGrams directData pair0266 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1459 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair1459 4 8 27 28 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair1459 266 1459 64 1 10 15 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 28 8 34 1 4 15 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0295 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 27 8 98 2 9 19 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0296 ordered_query1817 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27 28 4 98 2 8 18 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0563 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 27 4 34 1 5 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0564 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0214 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_1581 :
    rowColumnCheck integerGrams directData pair0266 1581 = true :=
  row_decoded_column integerGrams directData pair0266 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair1581 4 8 30 36 0 0 0 0 0 pair_query0266.permutations pair_query1581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair1581 266 1581 64 1 10 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1581 holo_map064 holo_dim1 holo_nums1 entry_holo1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    30 36 8 36 2 1 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 30 8 100 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 36 4 100 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 36 30 4 36 2 8 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query0572 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_1718 :
    rowColumnCheck integerGrams directData pair0266 1718 = true :=
  row_decoded_column integerGrams directData pair0266 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1718 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair1718 4 8 34 35 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair1718 266 1718 64 1 10 16 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 35 8 32 1 4 15 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0302 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 34 8 96 2 9 19 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0303 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 34 35 4 96 2 8 18 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0570 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 34 4 32 1 5 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0571
    ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0214 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_1819 :
    rowColumnCheck integerGrams directData pair0266 1819 = true :=
  row_decoded_column integerGrams directData pair0266 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair1819 4 8 37 43 0 0 0 0 0 pair_query0266.permutations pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair1819 266 1819 64 1 10 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 43 8 5 2 1 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 37 8 69 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 43 4 69 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 43 37 4 5 2 8 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_1928 :
    rowColumnCheck integerGrams directData pair0266 1928 = true :=
  row_decoded_column integerGrams directData pair0266 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1928 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair1928 4 8 41 42 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair1928 266 1928 64 1 10 17 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 42 8 1 1 4 15 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0309 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 41 8 65 2 9 19 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0310 ordered_query2755 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41 42 4 65 2 8 18 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0577 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 42 41 4 1 1 5 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0578 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0214 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_2074 :
    rowColumnCheck integerGrams directData pair0266 2074 = true :=
  row_decoded_column integerGrams directData pair0266 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair2074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair2074 4 8 47 53 0 0 0 0 0 pair_query0266.permutations pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair2074 266 2074 64 1 10 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    47 53 8 21 2 1 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 47 8 85 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 53 4 85 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53 47 4 21 2 8 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query3153 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_2143 :
    rowColumnCheck integerGrams directData pair0266 2143 = true :=
  row_decoded_column integerGrams directData pair0266 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair2143 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair2143 4 8 51 52 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair2143 266 2143 64 1 10 18 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 52 8 17 1 4 15 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0319 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 51 8 81 2 9 19 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0320 ordered_query3425 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51 52 4 81 2 8 18 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0587 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 52 51 4 17 1 5 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0588 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0214 (by decide +kernel) )) scalar065_11)

theorem coefficient_0266_2229 :
    rowColumnCheck integerGrams directData pair0266 2229 = true :=
  row_decoded_column integerGrams directData pair0266 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair2229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0266 pair2229 4 8 57 63 0 0 0 0 0 pair_query0266.permutations pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0266 pair2229 266 2229 64 1 10 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0266 pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    57 63 8 20 2 1 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 57 8 84 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 63 4 84 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0593 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 63 57 4 20 2 8 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query0599 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_0266_2258 :
    rowColumnCheck integerGrams directData pair0266 2258 = true :=
  row_decoded_column integerGrams directData pair0266 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair2258 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0266 pair2258 4 8 61 62 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0266.permutations
    pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData pair0266 pair2258 266 2258 64 1 10 19 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0266 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 62 8 16 1 4 15 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0329 ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 61 8 80 2 9 19 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0330 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 61 62 4 80 2 8 18 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0597 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 61 4 16 1 5 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0598
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0214 (by decide +kernel) )) scalar065_11)

theorem coefficient_0267_0013 :
    rowColumnCheck integerGrams directData pair0267 13 = true :=
  row_decoded_column integerGrams directData pair0267 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair0013 4 9 0 13 0 0 0 0 0 pair_query0267.permutations pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair0013 267 13 72 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    13 9 4 1 10 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0431 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 13 0 9 76 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 0 13 4 76 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0603 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 0 4 4 1 21 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_0078 :
    rowColumnCheck integerGrams directData pair0267 78 = true :=
  row_decoded_column integerGrams directData pair0267 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair0078 4 9 1 12 0 0 0 0 0 pair_query0267.permutations pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair0078 267 78 72 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1
    12 9 12 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 12 1 9 68 1 20 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 1 12 4 68 1 11 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12 1 4 12 2 21 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_0146 :
    rowColumnCheck integerGrams directData pair0267 146 = true :=
  row_decoded_column integerGrams directData pair0267 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0146 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267
    pair0146 4 9 2 15 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0267.permutations pair_query0146.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0267 pair0146 267 146 72 2 11 8 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0267 pair_query0146 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 15 9 140 2 10 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 2 9 196 2 20 8 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 15 4 196 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0605 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 2 4 140 2 22 1 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) )) scalar047_01)

theorem coefficient_0267_0209 :
    rowColumnCheck integerGrams directData pair0267 209 = true :=
  row_decoded_column integerGrams directData pair0267 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0209 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0267 pair0209 4 9 3 14 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0267.permutations
    pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData pair0267 pair0209 267 209 72 2 11 9 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0267
    pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 14 9 132 2 10 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0271 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    14 3 9 204 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0282 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 14 4 204 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0606 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    14 3 4 132 2 23 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0617 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) )) scalar047_00)

theorem coefficient_0267_0267 :
    rowColumnCheck integerGrams directData pair0267 267 = true :=
  row_decoded_column integerGrams directData pair0267 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0267 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0267 pair0267 4 9 4 9 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0267.permutations
    pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData pair0267 pair0267 267 267 72 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0267
    pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 9 9 0 0 4 9 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0277 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 9 4 9 72 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 9 4 72 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0607 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    9 4 4 0 0 9 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0612 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0607 (by decide +kernel) )) scalar047_03)

theorem coefficient_0267_0328 :
    rowColumnCheck integerGrams directData pair0267 328 = true :=
  row_decoded_column integerGrams directData pair0267 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0328 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0267 pair0328 4 9 5 8 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0267.permutations
    pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData pair0267 pair0328 267 328 72 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0267 pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 8 9 8 1 1 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    8 5 9 64 1 30 31 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 8 4 64 1 21 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0608 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0860 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    8 5 4 8 1 12 11 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0611 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0491 (by decide +kernel) )) scalar047_02)

theorem coefficient_0267_0392 :
    rowColumnCheck integerGrams directData pair0267 392 = true :=
  row_decoded_column integerGrams directData pair0267 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0392 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair0392 4 9 6 11 0 0 0 0 0 pair_query0267.permutations pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair0392 267 392 72 2 11 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 6 11 9 136 1 1 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 11 6 9 192 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 11 4 192 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 6 4 136 1 22 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_0451 :
    rowColumnCheck integerGrams directData pair0267 451 = true :=
  row_decoded_column integerGrams directData pair0267 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair0451 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair0451 4 9 7 10 0 0 0 0 0 pair_query0267.permutations pair_query0451.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair0451 267 451 72 2 11 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query0451 holo_map072 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 7 10 9 128 1 1 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0062 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 10 7 9 200 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 10 4 200 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0610 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 7 4 128 1 32 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_1008 :
    rowColumnCheck integerGrams directData pair0267 1008 = true :=
  row_decoded_column integerGrams directData pair0267 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair1008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair1008 4 9 17 22 0 0 0 0 0 pair_query0267.permutations pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair1008 267 1008 72 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 22 9 14 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 17 9 70 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 22 4 70 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0620 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 22 17 4 14 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0625 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_1337 :
    rowColumnCheck integerGrams directData pair0267 1337 = true :=
  row_decoded_column integerGrams directData pair0267 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair1337 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair1337 4 9 24 29 0 0 0 0 0 pair_query0267.permutations pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair1337 267 1337 72 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    24 29 9 46 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 24 9 102 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 29 4 102 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0627 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 29 24 4 46 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0632 ordered_query1612 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_1617 :
    rowColumnCheck integerGrams directData pair0267 1617 = true :=
  row_decoded_column integerGrams directData pair0267 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair1617 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair1617 4 9 31 36 0 0 0 0 0 pair_query0267.permutations pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair1617 267 1617 72 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    31 36 9 44 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 31 9 100 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query2086 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 36 4 100 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0634 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 36 31 4 44 3 5 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0639 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_1848 :
    rowColumnCheck integerGrams directData pair0267 1848 = true :=
  row_decoded_column integerGrams directData pair0267 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair1848 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair1848 4 9 38 43 0 0 0 0 0 pair_query0267.permutations pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair1848 267 1848 72 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 43 9 13 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 38 9 69 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 43 4 69 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 38 4 13 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0646 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_2093 :
    rowColumnCheck integerGrams directData pair0267 2093 = true :=
  row_decoded_column integerGrams directData pair0267 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair2093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair2093 4 9 48 53 0 0 0 0 0 pair_query0267.permutations pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair2093 267 2093 72 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    48 53 9 29 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 48 9 85 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 53 4 85 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 48 4 29 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0656 ordered_query3220 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0267_2238 :
    rowColumnCheck integerGrams directData pair0267 2238 = true :=
  row_decoded_column integerGrams directData pair0267 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0267 pair2238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0267 pair2238 4 9 58 63 0 0 0 0 0 pair_query0267.permutations pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0267 pair2238 267 2238 72 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0267 pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    58 63 9 28 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 58 9 84 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 63 4 84 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 63 58 4 28 3 5 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0666 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
