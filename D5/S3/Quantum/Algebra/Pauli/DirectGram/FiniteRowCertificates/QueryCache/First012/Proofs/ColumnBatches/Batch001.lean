/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch001.coefficient_0740_0327
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0740_0327 :
    rowColumnCheck integerGrams directData pair0740 327 = true :=
  row_decoded_column integerGrams directData pair0740 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0327 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair0327 12 14 5 7 0 0 0 0 0 pair_query0740.permutations pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair0327 740 327 136 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    5 7 14 76 2 24 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 7 5 14 196 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 7 12 196 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 5 12 76 2 26 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0347
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_0510 :
    rowColumnCheck integerGrams directData pair0740 510 = true :=
  row_decoded_column integerGrams directData pair0740 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0510 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0740 pair0510 12 14 8 10 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0740.permutations
    pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData pair0740 pair0510 740 510 136 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0740
    pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 10 14 4 1 30 22 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 8 14 140 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0814 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 10 12 140 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0946
    ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 8 12 4 1 32 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0948 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1300
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0740_0569 :
    rowColumnCheck integerGrams directData pair0740 569 = true :=
  row_decoded_column integerGrams directData pair0740 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0569 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair0569 12 14 9 11 0 0 0 0 0 pair_query0740.permutations pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair0569 740 569 136 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    9 11 14 12 2 24 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 11 9 14 132 2 24 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 11 12 132 2 26 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 9 12 12 2 26 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_0740 :
    rowColumnCheck integerGrams directData pair0740 740 = true :=
  row_decoded_column integerGrams directData pair0740 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0740 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0740 pair0740 12 14 12 14 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0740.permutations
    pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData pair0740 pair0740 740 740 136 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0740
    pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 14 14 0 0 12 14 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0818 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 14 12 14 136 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 14 12 136 1 13 13 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0950 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    14 12 12 0 0 14 12 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0952 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0950 (by decide +kernel) )) scalar057_06)

theorem coefficient_0740_0795 :
    rowColumnCheck integerGrams directData pair0740 795 = true :=
  row_decoded_column integerGrams directData pair0740 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0795 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair0795 12 14 13 15 0 0 0 0 0 pair_query0740.permutations pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair0795 740 795 136 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 15 14 8 1 3 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 15 13 14 128 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 15 12 128 1 23 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query1017 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 13 12 8 1 23 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953
    ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_0954 :
    rowColumnCheck integerGrams directData pair0740 954 = true :=
  row_decoded_column integerGrams directData pair0740 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0954 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740
    pair0954 12 14 16 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0740.permutations pair_query0954.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0740 pair0954 740 954 136 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0954 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 18 14 66 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0820 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 18 16 14 202 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0822 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 16 18 12 202 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1218 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 16 12 66 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0956 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0740_1005 :
    rowColumnCheck integerGrams directData pair0740 1005 = true :=
  row_decoded_column integerGrams directData pair0740 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair1005 12 14 17 19 0 0 0 0 0 pair_query0740.permutations pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair1005 740 1005 136 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 17 19 14 74 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0821 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 19 17 14 194 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0823 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 19 12 194 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0955 ordered_query1285 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 17 12 74 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0957 ordered_query1151 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_1290 :
    rowColumnCheck integerGrams directData pair0740 1290 = true :=
  row_decoded_column integerGrams directData pair0740 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1290 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740
    pair1290 12 14 23 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0740.permutations pair_query1290.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0740 pair1290 740 1290 136 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1290 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 25 14 98 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0827 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 25 23 14 234 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0829 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 23 25 12 234 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1687 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 23 12 98 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0740_1334 :
    rowColumnCheck integerGrams directData pair0740 1334 = true :=
  row_decoded_column integerGrams directData pair0740 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair1334 12 14 24 26 0 0 0 0 0 pair_query0740.permutations pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair1334 740 1334 136 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 24 26 14 106 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0828 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 26 24 14 226 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0830 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24 26 12 226 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1754 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 24 12 106 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0964 ordered_query1620 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_1577 :
    rowColumnCheck integerGrams directData pair0740 1577 = true :=
  row_decoded_column integerGrams directData pair0740 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1577 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740
    pair1577 12 14 30 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0740.permutations pair_query1577.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0740 pair1577 740 1577 136 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1577 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 32 14 96 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0834 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 32
    30 14 232 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0836 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 30 32 12 232 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0968
    ordered_query2156 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 30 12 96 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0970 ordered_query2022 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0740_1614 :
    rowColumnCheck integerGrams directData pair0740 1614 = true :=
  row_decoded_column integerGrams directData pair0740 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1614 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair1614 12 14 31 33 0 0 0 0 0 pair_query0740.permutations pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair1614 740 1614 136 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 31 33 14 104 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0835 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 33 31 14 224 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0837 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31 33 12 224 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0969 ordered_query2223 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 31 12 104 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0971 ordered_query2089 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_1815 :
    rowColumnCheck integerGrams directData pair0740 1815 = true :=
  row_decoded_column integerGrams directData pair0740 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1815 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740
    pair1815 12 14 37 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0740.permutations pair_query1815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0740 pair1815 740 1815 136 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1815 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 39 14 65 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0841 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 39 37 14 201 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0843 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 37 39 12 201 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0975 ordered_query2625 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 37 12 65 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0977 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0740_1845 :
    rowColumnCheck integerGrams directData pair0740 1845 = true :=
  row_decoded_column integerGrams directData pair0740 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1845 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair1845 12 14 38 40 0 0 0 0 0 pair_query0740.permutations pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair1845 740 1845 136 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 38 40 14 73 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 40 38 14 193 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38 40 12 193 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0976 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 38 12 73 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0978 ordered_query2558 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_2070 :
    rowColumnCheck integerGrams directData pair0740 2070 = true :=
  row_decoded_column integerGrams directData pair0740 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair2070 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740
    pair2070 12 14 47 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0740.permutations pair_query2070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0740 pair2070 740 2070 136 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0740 pair_query2070 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 49 14 81 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0851 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49 47 14 217 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0853 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 47 49 12 217 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0985 ordered_query3295 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 47 12 81 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0987 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0740_2090 :
    rowColumnCheck integerGrams directData pair0740 2090 = true :=
  row_decoded_column integerGrams directData pair0740 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair2090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair2090 12 14 48 50 0 0 0 0 0 pair_query0740.permutations pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair2090 740 2090 136 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 48 50 14 89 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 50 48 14 209 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48 50 12 209 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0986 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 48 12 89 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0988 ordered_query3228 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0740_2225 :
    rowColumnCheck integerGrams directData pair0740 2225 = true :=
  row_decoded_column integerGrams directData pair0740 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair2225 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740
    pair2225 12 14 57 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0740.permutations pair_query2225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0740 pair2225 740 2225 136 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0740 pair_query2225 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 59 14 80 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0861 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 59
    57 14 216 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0863 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 57 59 12 216 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0995
    ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 57 12 80 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0997 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0740_2235 :
    rowColumnCheck integerGrams directData pair0740 2235 = true :=
  row_decoded_column integerGrams directData pair0740 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair2235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0740 pair2235 12 14 58 60 0 0 0 0 0 pair_query0740.permutations pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0740 pair2235 740 2235 136 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0740 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 58 60 14 88 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 58 14 208 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 58 60 12 208 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0996 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 60 58 12 88 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0998 ordered_query3898 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_0003 :
    rowColumnCheck integerGrams directData pair0741 3 = true :=
  row_decoded_column integerGrams directData pair0741 pair0003 3 pair_query0003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0003 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0741 pair0003 12 15 0 3 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0741.permutations
    pair_query0003.permutations (row_hnum_of_cached_queries integerGrams directData pair0741 pair0003 741 3 128 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0741
    pair_query0003 holo_map128 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 3 15 64 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    3 0 15 192 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0807 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 3 12 192 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1005
    ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 0 12 64 1 13 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1008 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0741_0068 :
    rowColumnCheck integerGrams directData pair0741 68 = true :=
  row_decoded_column integerGrams directData pair0741 pair0068 68 pair_query0068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair0068 12 15 1 2 0 0 0 0 0 pair_query0741.permutations pair_query0068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair0068 741 68 128 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query0068 holo_map128 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    1 2 15 72 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 2 1 15 200 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 2 12 200 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 1 12 72 2 19 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0079 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_0265 :
    rowColumnCheck integerGrams directData pair0741 265 = true :=
  row_decoded_column integerGrams directData pair0741 pair0265 265 pair_query0265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0265 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0741 pair0265 12 15 4 7 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0741.permutations
    pair_query0265.permutations (row_hnum_of_cached_queries integerGrams directData pair0741 pair0265 741 265 128 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0741
    pair_query0265 holo_map128 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 7 15 68 1 30 23 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0808 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 7 4 15 196 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0811 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 7 12 196 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1009 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 7 4 12 68 1 33 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1012 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340 (by decide +kernel) )) scalar057_01)

theorem coefficient_0741_0326 :
    rowColumnCheck integerGrams directData pair0741 326 = true :=
  row_decoded_column integerGrams directData pair0741 pair0326 326 pair_query0326.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0326 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair0326 12 15 5 6 0 0 0 0 0 pair_query0741.permutations pair_query0326.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair0326 741 326 128 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query0326 holo_map128 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    5 6 15 76 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 6 5 15 204 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 6 12 204 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 5 12 76 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0347
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_0511 :
    rowColumnCheck integerGrams directData pair0741 511 = true :=
  row_decoded_column integerGrams directData pair0741 pair0511 511 pair_query0511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0511 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0741 pair0511 12 15 8 11 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0741.permutations
    pair_query0511.permutations (row_hnum_of_cached_queries integerGrams directData pair0741 pair0511 741 511 128 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0741
    pair_query0511 holo_map128 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 11 15 4 1 30 23 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 8 15 132 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0815 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 11 12 132 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1013
    ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 8 12 4 1 33 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1016 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0741_0568 :
    rowColumnCheck integerGrams directData pair0741 568 = true :=
  row_decoded_column integerGrams directData pair0741 pair0568 568 pair_query0568.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0568 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair0568 12 15 9 10 0 0 0 0 0 pair_query0741.permutations pair_query0568.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair0568 741 568 128 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query0568 holo_map128 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    9 10 15 12 2 24 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 10 9 15 140 2 24 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 10 12 140 2 27 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 9 12 12 2 27 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_0741 :
    rowColumnCheck integerGrams directData pair0741 741 = true :=
  row_decoded_column integerGrams directData pair0741 pair0741 741 pair_query0741.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0741 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0741 pair0741 12 15 12 15 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0741.permutations
    pair_query0741.permutations (row_hnum_of_cached_queries integerGrams directData pair0741 pair0741 741 741 128 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0741
    pair_query0741 holo_map128 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 15 15 0 0 12 15 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0819 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 15 12 15 128 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 15 12 128 1 13 13 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    15 12 12 0 0 15 12 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1020 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1017 (by decide +kernel) )) scalar057_06)

theorem coefficient_0741_0794 :
    rowColumnCheck integerGrams directData pair0741 794 = true :=
  row_decoded_column integerGrams directData pair0741 pair0794 794 pair_query0794.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0794 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair0794 12 15 13 14 0 0 0 0 0 pair_query0741.permutations pair_query0794.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair0794 741 794 128 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query0794 holo_map128 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 14 15 8 1 3 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 14 13 15 136 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 14 12 136 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query0950 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 13 12 8 1 33 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019
    ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_0955 :
    rowColumnCheck integerGrams directData pair0741 955 = true :=
  row_decoded_column integerGrams directData pair0741 pair0955 955 pair_query0955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair0955 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741
    pair0955 12 15 16 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0741.permutations pair_query0955.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0741 pair0955 741 955 128 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0741 pair_query0955 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 19 15 66 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0820 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 19 16 15 194 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0823 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 16 19 12 194 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1285 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 16 12 66 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1024 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0741_1004 :
    rowColumnCheck integerGrams directData pair0741 1004 = true :=
  row_decoded_column integerGrams directData pair0741 pair1004 1004 pair_query1004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair1004 12 15 17 18 0 0 0 0 0 pair_query0741.permutations pair_query1004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair1004 741 1004 128 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1004 holo_map128 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 17 18 15 74 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0821 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 18 17 15 202 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0822 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 18 12 202 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1022 ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 17 12 74 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1023 ordered_query1151 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_1291 :
    rowColumnCheck integerGrams directData pair0741 1291 = true :=
  row_decoded_column integerGrams directData pair0741 pair1291 1291 pair_query1291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1291 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741
    pair1291 12 15 23 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0741.permutations pair_query1291.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0741 pair1291 741 1291 128 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1291 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 26 15 98 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0827 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 26 23 15 226 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0830 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 23 26 12 226 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1754 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 23 12 98 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0741_1333 :
    rowColumnCheck integerGrams directData pair0741 1333 = true :=
  row_decoded_column integerGrams directData pair0741 pair1333 1333 pair_query1333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair1333 12 15 24 25 0 0 0 0 0 pair_query0741.permutations pair_query1333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair1333 741 1333 128 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1333 holo_map128 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 24 25 15 106 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0828 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 25 24 15 234 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0829 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 25 12 234 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1687 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 24 12 106 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1620 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_1578 :
    rowColumnCheck integerGrams directData pair0741 1578 = true :=
  row_decoded_column integerGrams directData pair0741 pair1578 1578 pair_query1578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1578 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741
    pair1578 12 15 30 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0741.permutations pair_query1578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0741 pair1578 741 1578 128 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1578 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 33 15 96 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0834 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 33
    30 15 224 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0837 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 30 33 12 224 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1035
    ordered_query2223 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 30 12 96 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1038 ordered_query2022 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0741_1613 :
    rowColumnCheck integerGrams directData pair0741 1613 = true :=
  row_decoded_column integerGrams directData pair0741 pair1613 1613 pair_query1613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1613 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair1613 12 15 31 32 0 0 0 0 0 pair_query0741.permutations pair_query1613.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair1613 741 1613 128 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1613 holo_map128 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 31 32 15 104 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0835 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 32 31 15 232 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0836 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 32 12 232 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1036 ordered_query2156 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 31 12 104 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1037 ordered_query2089 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_1816 :
    rowColumnCheck integerGrams directData pair0741 1816 = true :=
  row_decoded_column integerGrams directData pair0741 pair1816 1816 pair_query1816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1816 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741
    pair1816 12 15 37 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0741.permutations pair_query1816.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0741 pair1816 741 1816 128 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1816 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 40 15 65 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0841 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 40 37 15 193 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0844 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 37 40 12 193 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1042 ordered_query2692 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 37 12 65 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1045 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0741_1844 :
    rowColumnCheck integerGrams directData pair0741 1844 = true :=
  row_decoded_column integerGrams directData pair0741 pair1844 1844 pair_query1844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair1844 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair1844 12 15 38 39 0 0 0 0 0 pair_query0741.permutations pair_query1844.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair1844 741 1844 128 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query1844 holo_map128 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 38 39 15 73 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 39 38 15 201 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 39 12 201 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1043 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 38 12 73 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1044 ordered_query2558 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_2071 :
    rowColumnCheck integerGrams directData pair0741 2071 = true :=
  row_decoded_column integerGrams directData pair0741 pair2071 2071 pair_query2071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair2071 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741
    pair2071 12 15 47 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0741.permutations pair_query2071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0741 pair2071 741 2071 128 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0741 pair_query2071 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 50 15 81 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0851 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 50 47 15 209 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0854 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 47 50 12 209 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1052 ordered_query3362 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 47 12 81 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1055 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0741_2089 :
    rowColumnCheck integerGrams directData pair0741 2089 = true :=
  row_decoded_column integerGrams directData pair0741 pair2089 2089 pair_query2089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair2089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair2089 12 15 48 49 0 0 0 0 0 pair_query0741.permutations pair_query2089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair2089 741 2089 128 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query2089 holo_map128 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 48 49 15 89 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 49 48 15 217 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 49 12 217 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1053 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 48 12 89 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1054 ordered_query3228 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0741_2226 :
    rowColumnCheck integerGrams directData pair0741 2226 = true :=
  row_decoded_column integerGrams directData pair0741 pair2226 2226 pair_query2226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair2226 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741
    pair2226 12 15 57 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0741.permutations pair_query2226.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0741 pair2226 741 2226 128 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0741 pair_query2226 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 60 15 80 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0861 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 60
    57 15 208 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0864 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 57 60 12 208 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1062
    ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 57 12 80 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1065 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0741_2234 :
    rowColumnCheck integerGrams directData pair0741 2234 = true :=
  row_decoded_column integerGrams directData pair0741 pair2234 2234 pair_query2234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0741 pair2234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0741 pair2234 12 15 58 59 0 0 0 0 0 pair_query0741.permutations pair_query2234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0741 pair2234 741 2234 128 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0741 pair_query2234 holo_map128 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    12 58 59 15 88 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 58 15 216 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 59 12 216 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1063 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 58 12 88 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1064 ordered_query3898 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0742_0022 :
    rowColumnCheck integerGrams directData pair0742 22 = true :=
  row_decoded_column integerGrams directData pair0742 pair0022 22 pair_query0022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0022 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0742 pair0022 12 16 0 22 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0742.permutations
    pair_query0022.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair0022 742 22 66 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query0022 holo_map066 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 22 16 64 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 0 16 2 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0826 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 22 12 2 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 22 0 12 64 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1094 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) )) scalar030_05)

theorem coefficient_0742_0279 :
    rowColumnCheck integerGrams directData pair0742 279 = true :=
  row_decoded_column integerGrams directData pair0742 pair0279 279 pair_query0279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0279 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0742 pair0279 12 16 4 21 0 0 0 0 0 pair_query0742.permutations pair_query0279.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0742 pair0279 742 279 66 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0742 pair_query0279 holo_map066 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4
    21 16 68 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 21 4 16 6 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 4 21 12 6 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1076 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 4 12 68 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )) scalar065_10)

theorem coefficient_0742_0520 :
    rowColumnCheck integerGrams directData pair0742 520 = true :=
  row_decoded_column integerGrams directData pair0742 pair0520 520 pair_query0520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0520 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0742 pair0520 12 16 8 20 0 0 0 0 0 pair_query0742.permutations pair_query0520.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0742 pair0520 742 520 66 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0742 pair_query0520 holo_map066 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8
    20 16 4 1 30 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 20 8 16 70 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 8 20 12 70 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1080 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 8 12 4 1 4 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0548 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )) scalar065_10)

theorem coefficient_0742_0742 :
    rowColumnCheck integerGrams directData pair0742 742 = true :=
  row_decoded_column integerGrams directData pair0742 pair0742 742 pair_query0742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0742 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0742
    pair0742 12 16 12 16 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0742.permutations pair_query0742.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0742 pair0742 742 742 66 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0742 pair_query0742 holo_map066 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 16 16 0 0 12 16 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816
    ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0820 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 12 16 66 2 1 1 28
    1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0820 ordered_query0820 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 12 16 12 66 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1084 ordered_query1084
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 12 12 0 0 16 12 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1084 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0742_0797 :
    rowColumnCheck integerGrams directData pair0742 797 = true :=
  row_decoded_column integerGrams directData pair0742 pair0797 797 pair_query0797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0797 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0742 pair0797 12 16 13 17 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0742.permutations
    pair_query0797.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair0797 742 797 66 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query0797 holo_map066 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 17 16 8 1 3 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0817 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    17 13 16 74 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0821 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 13 17 12 74 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1085
    ordered_query1151 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 13 12 8 1 4 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0173
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0742_0851 :
    rowColumnCheck integerGrams directData pair0742 851 = true :=
  row_decoded_column integerGrams directData pair0742 pair0851 851 pair_query0851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0851 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0742 pair0851 12 16 14 18 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0742.permutations
    pair_query0851.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair0851 742 851 66 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query0851 holo_map066 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 18 16 136 1 3 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0818 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    18 14 16 202 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0822 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 14 18 12 202 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1086
    ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 14 12 136 1 4 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0173
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0742_0904 :
    rowColumnCheck integerGrams directData pair0742 904 = true :=
  row_decoded_column integerGrams directData pair0742 pair0904 904 pair_query0904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair0904 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0742 pair0904 12 16 15 19 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0742.permutations
    pair_query0904.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair0904 742 904 66 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query0904 holo_map066 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 19 16 128 1 3 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0819 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    19 15 16 194 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0823 ordered_query1021 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 15 19 12 194 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1087
    ordered_query1285 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 15 12 128 1 4 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1091 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0173
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0742_1301 :
    rowColumnCheck integerGrams directData pair0742 1301 = true :=
  row_decoded_column integerGrams directData pair0742 pair1301 1301 pair_query1301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair1301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0742 pair1301 12 16 23 36 0 0 0 0 0 pair_query0742.permutations pair_query1301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0742 pair1301 742 1301 66 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0742 pair_query1301 holo_map066 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23
    36 16 98 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0827 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 36 23 16 32 1 6 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23 36 12 32 1 30 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 36 23 12 98 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1108 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0742_1466 :
    rowColumnCheck integerGrams directData pair0742 1466 = true :=
  row_decoded_column integerGrams directData pair0742 pair1466 1466 pair_query1466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair1466 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0742 pair1466 12 16 27 35 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0742.permutations
    pair_query1466.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair1466 742 1466 66 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query1466 holo_map066 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27 35 16 102 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0831 ordered_query2361 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 35 27 16 36 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0839 ordered_query1825
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 27 35 12 36 2 24 18 28 (-1) 1
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1099 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 35 27 12 102 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
    ordered_query1107 ordered_query1821 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0742_1504 :
    rowColumnCheck integerGrams directData pair0742 1504 = true :=
  row_decoded_column integerGrams directData pair0742 pair1504 1504 pair_query1504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair1504 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0742
    pair1504 12 16 28 34 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0742.permutations pair_query1504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0742 pair1504 742 1504 66 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0742 pair_query1504 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 28 34 16 38 2 9 25 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0832 ordered_query2294 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34 28 16 100 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0838 ordered_query1892 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 28 34 12 100 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1100
    ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 34 28 12 38 2 20 18
    28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1106 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0742_1538 :
    rowColumnCheck integerGrams directData pair0742 1538 = true :=
  row_decoded_column integerGrams directData pair0742 pair1538 1538 pair_query1538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair1538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0742 pair1538 12 16 29 30 0 0 0 0 0 pair_query0742.permutations pair_query1538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0742 pair1538 742 1538 66 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0742 pair_query1538 holo_map066 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29
    30 16 34 1 6 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 30 29 16 96 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0834 ordered_query1959 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 29 30 12 96 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1101 ordered_query2022
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 30 29 12 34 1 20 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1102 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )) scalar065_10)

theorem coefficient_0742_1979 :
    rowColumnCheck integerGrams directData pair0742 1979 = true :=
  row_decoded_column integerGrams directData pair0742 pair1979 1979 pair_query1979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair1979 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0742 pair1979 12 16 43 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0742.permutations
    pair_query1979.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair1979 742 1979 66 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query1979 holo_map066 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43 44 16 1 1 6 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0847 ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 44 43 16 67 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0848 ordered_query2897 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 43 44 12 67 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1115 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    44 43 12 1 1 7 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1116 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0296 (by decide +kernel) )) scalar063_03)

theorem coefficient_0742_2174 :
    rowColumnCheck integerGrams directData pair0742 2174 = true :=
  row_decoded_column integerGrams directData pair0742 pair2174 2174 pair_query2174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair2174 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0742 pair2174 12 16 53 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0742.permutations
    pair_query2174.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair2174 742 2174 66 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query2174 holo_map066 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53 54 16 17 1 6 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0857 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 54 53 16 83 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0858 ordered_query3567 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 53 54 12 83 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1125 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    54 53 12 17 1 7 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0296 (by decide +kernel) )) scalar063_03)

theorem coefficient_0742_2269 :
    rowColumnCheck integerGrams directData pair0742 2269 = true :=
  row_decoded_column integerGrams directData pair0742 pair2269 2269 pair_query2269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0742 pair2269 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0742 pair2269 12 16 63 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0742.permutations
    pair_query2269.permutations (row_hnum_of_cached_queries integerGrams directData pair0742 pair2269 742 2269 66 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0742
    pair_query2269 holo_map066 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 63 64 16 16 1 6 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0867 ordered_query4304 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 64 63 16 82 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0868 ordered_query4237 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 63 64 12 82 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1135 ordered_query4300 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 63 12 16 1 7 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1136 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0296 (by decide +kernel) )) scalar063_03)

theorem coefficient_0743_0088 :
    rowColumnCheck integerGrams directData pair0743 88 = true :=
  row_decoded_column integerGrams directData pair0743 pair0088 88 pair_query0088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0088 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743
    pair0088 12 17 1 22 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0743.permutations pair_query0088.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0743 pair0088 743 88 74 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0088 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 22 17 72 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0805 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 1 17 2 1 6 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0826 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 1 22 12 2 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1140
    ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 1 12 72 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0743_0341 :
    rowColumnCheck integerGrams directData pair0743 341 = true :=
  row_decoded_column integerGrams directData pair0743 pair0341 341 pair_query0341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0341 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743 pair0341 12 17 5 21 0 0 0 0 0 pair_query0743.permutations pair_query0341.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0743 pair0341 743 341 74 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0341 holo_map074 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5
    21 17 76 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 21 5 17 6 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5 21 12 6 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1144 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 5 12 76 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0347 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0743_0578 :
    rowColumnCheck integerGrams directData pair0743 578 = true :=
  row_decoded_column integerGrams directData pair0743 pair0578 578 pair_query0578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0578 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743 pair0578 12 17 9 20 0 0 0 0 0 pair_query0743.permutations pair_query0578.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0743 pair0578 743 578 74 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0578 holo_map074 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9
    20 17 12 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 20 9 17 70 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 20 12 70 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1148 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 9 12 12 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0743_0743 :
    rowColumnCheck integerGrams directData pair0743 743 = true :=
  row_decoded_column integerGrams directData pair0743 pair0743 743 pair_query0743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0743 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0743 pair0743 12 17 12 17 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0743.permutations
    pair_query0743.permutations (row_hnum_of_cached_queries integerGrams directData pair0743 pair0743 743 743 74 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0743
    pair_query0743 holo_map074 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 17 17 0 0 12 17 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0821 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 17 12 17 74 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0821 ordered_query0821 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 12 17 12 74 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1151 ordered_query1151 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    17 12 12 0 0 17 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1156 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1151 (by decide +kernel) )) scalar030_06)

theorem coefficient_0743_0796 :
    rowColumnCheck integerGrams directData pair0743 796 = true :=
  row_decoded_column integerGrams directData pair0743 pair0796 796 pair_query0796.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0796 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743
    pair0796 12 17 13 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0743.permutations pair_query0796.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0743 pair0796 743 796 74 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0796 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 16 17 8 1 3 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0817 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 13 17 66 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0820 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 17 13 16 12 66 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1152 ordered_query1084 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 13 12 8 1 14 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1155 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) )) scalar030_03)

theorem coefficient_0743_0852 :
    rowColumnCheck integerGrams directData pair0743 852 = true :=
  row_decoded_column integerGrams directData pair0743 pair0852 852 pair_query0852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0852 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743 pair0852 12 17 14 19 0 0 0 0 0 pair_query0743.permutations pair_query0852.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0743 pair0852 743 852 74 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0852 holo_map074 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 19
    17 136 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 19 14 17 194 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0823 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 19 12 194 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1153 ordered_query1285 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 14 12 136 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0743_0903 :
    rowColumnCheck integerGrams directData pair0743 903 = true :=
  row_decoded_column integerGrams directData pair0743 pair0903 903 pair_query0903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0903 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743 pair0903 12 17 15 18 0 0 0 0 0 pair_query0743.permutations pair_query0903.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0743 pair0903 743 903 74 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0903 holo_map074 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 18
    17 128 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 18 15 17 202 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0822 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 18 12 202 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1154 ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 15 12 128 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0743_1344 :
    rowColumnCheck integerGrams directData pair0743 1344 = true :=
  row_decoded_column integerGrams directData pair0743 pair1344 1344 pair_query1344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair1344 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743 pair1344 12 17 24 36 0 0 0 0 0 pair_query0743.permutations pair_query1344.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0743 pair1344 743 1344 74 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0743 pair_query1344 holo_map074 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 24
    36 17 106 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0828 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 36 24 17 32 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 36 12 32 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 36 24 12 106 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1175 ordered_query1620 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0743_1539 :
    rowColumnCheck integerGrams directData pair0743 1539 = true :=
  row_decoded_column integerGrams directData pair0743 pair1539 1539 pair_query1539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair1539 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0743 pair1539 12 17 29 31 0 0 0 0 0 pair_query0743.permutations pair_query1539.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0743 pair1539 743 1539 74 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0743 pair_query1539 holo_map074 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29
    31 17 34 1 6 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 31 29 17 104 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0835 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29 31 12 104 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1168 ordered_query2089 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 31 29 12 34 1 21 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query1955
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) )) scalar065_10)

theorem coefficient_0744_0153 :
    rowColumnCheck integerGrams directData pair0744 153 = true :=
  row_decoded_column integerGrams directData pair0744 pair0153 153 pair_query0153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0153 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744
    pair0153 12 18 2 22 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0744.permutations pair_query0153.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0744 pair0153 744 153 202 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0153 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 22 18 200 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0806 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 2 18 2 1 6 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0826 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 2 22 12 2 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1208
    ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 2 12 200 2 2 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0744_0402 :
    rowColumnCheck integerGrams directData pair0744 402 = true :=
  row_decoded_column integerGrams directData pair0744 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0402 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744 pair0402 12 18 6 21 0 0 0 0 0 pair_query0744.permutations pair_query0402.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0744 pair0402 744 402 202 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0402 holo_map202 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6
    21 18 204 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 21 6 18 6 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 6 21 12 6 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1212 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 6 12 204 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0414 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0744_0635 :
    rowColumnCheck integerGrams directData pair0744 635 = true :=
  row_decoded_column integerGrams directData pair0744 pair0635 635 pair_query0635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0635 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744 pair0635 12 18 10 20 0 0 0 0 0 pair_query0744.permutations pair_query0635.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0744 pair0635 744 635 202 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0635 holo_map202 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 20 18 140 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 20 10 18 70 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 20 12 70 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 10 12 140 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0682 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0744_0744 :
    rowColumnCheck integerGrams directData pair0744 744 = true :=
  row_decoded_column integerGrams directData pair0744 pair0744 744 pair_query0744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0744 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0744 pair0744 12 18 12 18 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0744.permutations
    pair_query0744.permutations (row_hnum_of_cached_queries integerGrams directData pair0744 pair0744 744 744 202 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0744
    pair_query0744 holo_map202 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 18 18 0 0 12 18 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0822 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 18 12 18 202 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0822 ordered_query0822 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 12 18 12 202 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1218 ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    18 12 12 0 0 18 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1224 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1218 (by decide +kernel) )) scalar030_06)

theorem coefficient_0744_0799 :
    rowColumnCheck integerGrams directData pair0744 799 = true :=
  row_decoded_column integerGrams directData pair0744 pair0799 799 pair_query0799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0799 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744 pair0799 12 18 13 19 0 0 0 0 0 pair_query0744.permutations pair_query0799.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0744 pair0799 744 799 202 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0799 holo_map202 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 19 18 8 1 3 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 19 13 18 194 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0823 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 19 12 194 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1219 ordered_query1285 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 13 12 8 1 24 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0744_0849 :
    rowColumnCheck integerGrams directData pair0744 849 = true :=
  row_decoded_column integerGrams directData pair0744 pair0849 849 pair_query0849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0849 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744
    pair0849 12 18 14 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0744.permutations pair_query0849.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0744 pair0849 744 849 202 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0849 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 16 18 136 1 3 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0818 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 14 18 66 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0820 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 14 16 12 66 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1220 ordered_query1084 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 14 12 136 1 14 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1222 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) )) scalar030_03)

theorem coefficient_0744_0902 :
    rowColumnCheck integerGrams directData pair0744 902 = true :=
  row_decoded_column integerGrams directData pair0744 pair0902 902 pair_query0902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0902 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744 pair0902 12 18 15 17 0 0 0 0 0 pair_query0744.permutations pair_query0902.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0744 pair0902 744 902 202 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0902 holo_map202 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    15 17 18 128 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 17 15 18 74 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0821 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 17 12 74 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1221 ordered_query1151 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 15 12 128 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0744_1386 :
    rowColumnCheck integerGrams directData pair0744 1386 = true :=
  row_decoded_column integerGrams directData pair0744 pair1386 1386 pair_query1386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair1386 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744 pair1386 12 18 25 36 0 0 0 0 0 pair_query0744.permutations pair_query1386.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0744 pair1386 744 1386 202 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0744 pair_query1386 holo_map202 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 25
    36 18 234 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0829 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 36 25 18 32 1 6 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 36 12 32 1 32 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 36 25 12 234 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1242 ordered_query1687 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0744_1540 :
    rowColumnCheck integerGrams directData pair0744 1540 = true :=
  row_decoded_column integerGrams directData pair0744 pair1540 1540 pair_query1540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair1540 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0744 pair1540 12 18 29 32 0 0 0 0 0 pair_query0744.permutations pair_query1540.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0744 pair1540 744 1540 202 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0744 pair_query1540 holo_map202 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29
    32 18 34 1 6 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 32 29 18 232 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0836 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 32 12 232 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1235 ordered_query2156 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32 29 12 34 1 22 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query1955
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )) scalar065_10)

theorem coefficient_0745_0217 :
    rowColumnCheck integerGrams directData pair0745 217 = true :=
  row_decoded_column integerGrams directData pair0745 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0217 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0745
    pair0217 12 19 3 22 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0745.permutations pair_query0217.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0745 pair0217 745 217 194 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0217 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 22 19 192 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0807 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 3 19 2 1 6 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0826 ordered_query0220 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 3 22 12 2 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1276
    ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 3 12 192 2 2 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0745_0462 :
    rowColumnCheck integerGrams directData pair0745 462 = true :=
  row_decoded_column integerGrams directData pair0745 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0462 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0745 pair0462 12 19 7 21 0 0 0 0 0 pair_query0745.permutations pair_query0462.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0745 pair0462 745 462 194 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0462 holo_map194 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7
    21 19 196 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 21 7 19 6 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query0488 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 7 21 12 6 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1280 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 7 12 196 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0481 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0745_0691 :
    rowColumnCheck integerGrams directData pair0745 691 = true :=
  row_decoded_column integerGrams directData pair0745 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0691 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0745 pair0691 12 19 11 20 0 0 0 0 0 pair_query0745.permutations pair_query0691.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0745 pair0691 745 691 194 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0691 holo_map194 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 20 19 132 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 20 11 19 70 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 20 12 70 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1284 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 11 12 132 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0749 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
