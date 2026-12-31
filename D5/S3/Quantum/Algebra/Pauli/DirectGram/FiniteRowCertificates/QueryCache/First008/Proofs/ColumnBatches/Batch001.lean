/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch001.coefficient_0510_0327
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0510_0327 :
    rowColumnCheck integerGrams directData pair0510 327 = true :=
  row_decoded_column integerGrams directData pair0510 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0327 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair0327 8 10 5 7 0 0 0 0 0 pair_query0510.permutations pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair0327 510 327 136 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    5 7 10 72 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 7 5 10 192 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 7 8 192 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 5 8 72 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query0343
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_0510 :
    rowColumnCheck integerGrams directData pair0510 510 = true :=
  row_decoded_column integerGrams directData pair0510 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0510 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0510 pair0510 8 10 8 10 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0510.permutations
    pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData pair0510 pair0510 510 510 136 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0510
    pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 10 10 0 0 8 10 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0546 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 10 8 10 136 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 10 8 136 1 12 12 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    10 8 8 0 0 10 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0680 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0678 (by decide +kernel) )) scalar057_06)

theorem coefficient_0510_0569 :
    rowColumnCheck integerGrams directData pair0510 569 = true :=
  row_decoded_column integerGrams directData pair0510 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0569 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair0569 8 10 9 11 0 0 0 0 0 pair_query0510.permutations pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair0569 510 569 136 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    9 11 10 8 1 2 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 11 9 10 128 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 11 8 128 1 22 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 9 8 8 1 22 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_0740 :
    rowColumnCheck integerGrams directData pair0510 740 = true :=
  row_decoded_column integerGrams directData pair0510 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0740 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0510 pair0740 8 10 12 14 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0510.permutations
    pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData pair0510 pair0740 510 740 136 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0510
    pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 14 10 4 1 20 32 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    14 12 10 140 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0550 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 14 8 140 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0682
    ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 12 8 4 1 22 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0684 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0910
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0510_0795 :
    rowColumnCheck integerGrams directData pair0510 795 = true :=
  row_decoded_column integerGrams directData pair0510 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0795 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair0795 8 10 13 15 0 0 0 0 0 pair_query0510.permutations pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair0795 510 795 136 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    13 15 10 12 2 20 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 15 13 10 132 2 20 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 15 8 132 2 22 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 13 8 12 2 22 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_0954 :
    rowColumnCheck integerGrams directData pair0510 954 = true :=
  row_decoded_column integerGrams directData pair0510 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0954 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510
    pair0954 8 10 16 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0510.permutations pair_query0954.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0510 pair0954 510 954 136 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0954 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 18 10 70 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 18 16 10 206 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0554 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 16 18 8 206 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0686 ordered_query1214 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 16 8 70 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0688 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0510_1005 :
    rowColumnCheck integerGrams directData pair0510 1005 = true :=
  row_decoded_column integerGrams directData pair0510 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair1005 8 10 17 19 0 0 0 0 0 pair_query0510.permutations pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair1005 510 1005 136 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 19 10 78 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 19 17 10 198 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 19 8 198 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0687 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 17 8 78 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0689 ordered_query1147 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_1290 :
    rowColumnCheck integerGrams directData pair0510 1290 = true :=
  row_decoded_column integerGrams directData pair0510 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1290 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510
    pair1290 8 10 23 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0510.permutations pair_query1290.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0510 pair1290 510 1290 136 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1290 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 25 10 102 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25 23 10 238 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0561 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 23 25 8 238 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0693 ordered_query1683 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 23 8 102 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0695 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0510_1334 :
    rowColumnCheck integerGrams directData pair0510 1334 = true :=
  row_decoded_column integerGrams directData pair0510 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair1334 8 10 24 26 0 0 0 0 0 pair_query0510.permutations pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair1334 510 1334 136 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    24 26 10 110 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 26 24 10 230 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 26 8 230 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0694 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 24 8 110 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0696 ordered_query1616 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_1577 :
    rowColumnCheck integerGrams directData pair0510 1577 = true :=
  row_decoded_column integerGrams directData pair0510 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1577 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510
    pair1577 8 10 30 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0510.permutations pair_query1577.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0510 pair1577 510 1577 136 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1577 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 32 10 100 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0566 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 32
    30 10 236 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0568 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 30 32 8 236 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0700
    ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 30 8 100 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0702 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0510_1614 :
    rowColumnCheck integerGrams directData pair0510 1614 = true :=
  row_decoded_column integerGrams directData pair0510 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1614 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair1614 8 10 31 33 0 0 0 0 0 pair_query0510.permutations pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair1614 510 1614 136 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    31 33 10 108 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 31 10 228 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 33 8 228 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0701 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 33 31 8 108 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0703 ordered_query2085 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_1815 :
    rowColumnCheck integerGrams directData pair0510 1815 = true :=
  row_decoded_column integerGrams directData pair0510 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1815 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510
    pair1815 8 10 37 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0510.permutations pair_query1815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0510 pair1815 510 1815 136 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1815 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 39 10 69 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0573 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 39 37 10 205 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0575 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 37 39 8 205 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0707 ordered_query2621 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 37 8 69 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0709 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0510_1845 :
    rowColumnCheck integerGrams directData pair0510 1845 = true :=
  row_decoded_column integerGrams directData pair0510 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1845 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair1845 8 10 38 40 0 0 0 0 0 pair_query0510.permutations pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair1845 510 1845 136 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    38 40 10 77 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 40 38 10 197 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 40 8 197 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0708 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 38 8 77 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0710 ordered_query2554 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_2070 :
    rowColumnCheck integerGrams directData pair0510 2070 = true :=
  row_decoded_column integerGrams directData pair0510 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2070 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510
    pair2070 8 10 47 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0510.permutations pair_query2070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0510 pair2070 510 2070 136 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2070 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 49 10 85 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0583 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49 47 10 221 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0585 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 47 49 8 221 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0717 ordered_query3291 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 47 8 85 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0719 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0510_2090 :
    rowColumnCheck integerGrams directData pair0510 2090 = true :=
  row_decoded_column integerGrams directData pair0510 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair2090 8 10 48 50 0 0 0 0 0 pair_query0510.permutations pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair2090 510 2090 136 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    48 50 10 93 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 50 48 10 213 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 50 8 213 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0718 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 48 8 93 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0720 ordered_query3224 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0510_2225 :
    rowColumnCheck integerGrams directData pair0510 2225 = true :=
  row_decoded_column integerGrams directData pair0510 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2225 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510
    pair2225 8 10 57 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0510.permutations pair_query2225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0510 pair2225 510 2225 136 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2225 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 59 10 84 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0593 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 59
    57 10 220 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0595 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 57 59 8 220 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0727
    ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 57 8 84 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0729 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0510_2235 :
    rowColumnCheck integerGrams directData pair0510 2235 = true :=
  row_decoded_column integerGrams directData pair0510 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0510 pair2235 8 10 58 60 0 0 0 0 0 pair_query0510.permutations pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0510 pair2235 510 2235 136 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    58 60 10 92 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 60 58 10 212 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 60 8 212 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0728 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 60 58 8 92 3 3 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0730 ordered_query3894 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_0003 :
    rowColumnCheck integerGrams directData pair0511 3 = true :=
  row_decoded_column integerGrams directData pair0511 pair0003 3 pair_query0003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0003 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0511 pair0003 8 11 0 3 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0511.permutations
    pair_query0003.permutations (row_hnum_of_cached_queries integerGrams directData pair0511 pair0003 511 3 128 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0511
    pair_query0003 holo_map128 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 3 11 68 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    3 0 11 196 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0539 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 3 8 196 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0737
    ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 0 8 68 1 13 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0740 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0511_0068 :
    rowColumnCheck integerGrams directData pair0511 68 = true :=
  row_decoded_column integerGrams directData pair0511 pair0068 68 pair_query0068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair0068 8 11 1 2 0 0 0 0 0 pair_query0511.permutations pair_query0068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair0068 511 68 128 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0068 holo_map128 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1
    2 11 76 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 2 1 11 204 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 2 8 204 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 1 8 76 2 19 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query0075 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_0265 :
    rowColumnCheck integerGrams directData pair0511 265 = true :=
  row_decoded_column integerGrams directData pair0511 pair0265 265 pair_query0265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0265 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0511 pair0265 8 11 4 7 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0511.permutations
    pair_query0265.permutations (row_hnum_of_cached_queries integerGrams directData pair0511 pair0265 511 265 128 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0511
    pair_query0265 holo_map128 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 7 11 64 1 20 33 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0540 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 7 4 11 192 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0543 ordered_query0279 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 7 8 192 2 21 25 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0741 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 7 4 8 64 1 23 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0744 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950 (by decide +kernel) )) scalar057_01)

theorem coefficient_0511_0326 :
    rowColumnCheck integerGrams directData pair0511 326 = true :=
  row_decoded_column integerGrams directData pair0511 pair0326 326 pair_query0326.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0326 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair0326 8 11 5 6 0 0 0 0 0 pair_query0511.permutations pair_query0326.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair0326 511 326 128 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0326 holo_map128 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    5 6 11 72 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 6 5 11 200 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 6 8 200 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0742 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 5 8 72 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0343
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_0511 :
    rowColumnCheck integerGrams directData pair0511 511 = true :=
  row_decoded_column integerGrams directData pair0511 pair0511 511 pair_query0511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0511 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0511 pair0511 8 11 8 11 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0511.permutations
    pair_query0511.permutations (row_hnum_of_cached_queries integerGrams directData pair0511 pair0511 511 511 128 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0511
    pair_query0511 holo_map128 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 11 11 0 0 8 11 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0547 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 11 8 11 128 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 11 8 128 1 12 12 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0745 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    11 8 8 0 0 11 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0748 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0745 (by decide +kernel) )) scalar057_06)

theorem coefficient_0511_0568 :
    rowColumnCheck integerGrams directData pair0511 568 = true :=
  row_decoded_column integerGrams directData pair0511 pair0568 568 pair_query0568.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0568 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair0568 8 11 9 10 0 0 0 0 0 pair_query0511.permutations pair_query0568.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair0568 511 568 128 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0568 holo_map128 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    9 10 11 8 1 2 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 10 9 11 136 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 10 8 136 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 9 8 8 1 32 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_0741 :
    rowColumnCheck integerGrams directData pair0511 741 = true :=
  row_decoded_column integerGrams directData pair0511 pair0741 741 pair_query0741.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0741 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0511 pair0741 8 11 12 15 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0511.permutations
    pair_query0741.permutations (row_hnum_of_cached_queries integerGrams directData pair0511 pair0741 511 741 128 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0511
    pair_query0741 holo_map128 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 15 11 4 1 20 33 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    15 12 11 132 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0551 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 15 8 132 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0749
    ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 12 8 4 1 23 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0752 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0511_0794 :
    rowColumnCheck integerGrams directData pair0511 794 = true :=
  row_decoded_column integerGrams directData pair0511 pair0794 794 pair_query0794.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0794 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair0794 8 11 13 14 0 0 0 0 0 pair_query0511.permutations pair_query0794.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair0794 511 794 128 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0794 holo_map128 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    13 14 11 12 2 20 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 14 13 11 140 2 20 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 14 8 140 2 23 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 13 8 12 2 23 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_0955 :
    rowColumnCheck integerGrams directData pair0511 955 = true :=
  row_decoded_column integerGrams directData pair0511 pair0955 955 pair_query0955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0955 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511
    pair0955 8 11 16 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0511.permutations pair_query0955.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0511 pair0955 511 955 128 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0955 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 19 11 70 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 19 16 11 198 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0555 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 16 19 8 198 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0753 ordered_query1281 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 16 8 70 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0756 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0511_1004 :
    rowColumnCheck integerGrams directData pair0511 1004 = true :=
  row_decoded_column integerGrams directData pair0511 pair1004 1004 pair_query1004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair1004 8 11 17 18 0 0 0 0 0 pair_query0511.permutations pair_query1004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair1004 511 1004 128 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1004 holo_map128 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 18 11 78 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 18 17 11 206 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 18 8 206 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0754 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 17 8 78 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0755 ordered_query1147 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_1291 :
    rowColumnCheck integerGrams directData pair0511 1291 = true :=
  row_decoded_column integerGrams directData pair0511 pair1291 1291 pair_query1291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1291 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511
    pair1291 8 11 23 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0511.permutations pair_query1291.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0511 pair1291 511 1291 128 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1291 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 26 11 102 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 26 23 11 230 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0562 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 23 26 8 230 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0760 ordered_query1750 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 23 8 102 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0763 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0511_1333 :
    rowColumnCheck integerGrams directData pair0511 1333 = true :=
  row_decoded_column integerGrams directData pair0511 pair1333 1333 pair_query1333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair1333 8 11 24 25 0 0 0 0 0 pair_query0511.permutations pair_query1333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair1333 511 1333 128 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1333 holo_map128 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    24 25 11 110 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 25 24 11 238 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 25 8 238 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0761 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 24 8 110 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0762 ordered_query1616 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_1578 :
    rowColumnCheck integerGrams directData pair0511 1578 = true :=
  row_decoded_column integerGrams directData pair0511 pair1578 1578 pair_query1578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1578 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511
    pair1578 8 11 30 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0511.permutations pair_query1578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0511 pair1578 511 1578 128 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1578 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 33 11 100 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0566 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 33
    30 11 228 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0569 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 30 33 8 228 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0767
    ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 30 8 100 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0770 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0511_1613 :
    rowColumnCheck integerGrams directData pair0511 1613 = true :=
  row_decoded_column integerGrams directData pair0511 pair1613 1613 pair_query1613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1613 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair1613 8 11 31 32 0 0 0 0 0 pair_query0511.permutations pair_query1613.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair1613 511 1613 128 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1613 holo_map128 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    31 32 11 108 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 31 11 236 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 32 8 236 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0768 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 31 8 108 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0769 ordered_query2085 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_1816 :
    rowColumnCheck integerGrams directData pair0511 1816 = true :=
  row_decoded_column integerGrams directData pair0511 pair1816 1816 pair_query1816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1816 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511
    pair1816 8 11 37 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0511.permutations pair_query1816.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0511 pair1816 511 1816 128 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1816 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 40 11 69 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0573 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 40 37 11 197 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0576 ordered_query2490 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 37 40 8 197 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0774 ordered_query2688 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 40 37 8 69 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0777 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0511_1844 :
    rowColumnCheck integerGrams directData pair0511 1844 = true :=
  row_decoded_column integerGrams directData pair0511 pair1844 1844 pair_query1844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1844 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair1844 8 11 38 39 0 0 0 0 0 pair_query0511.permutations pair_query1844.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair1844 511 1844 128 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1844 holo_map128 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    38 39 11 77 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 39 38 11 205 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 39 8 205 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0775 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 38 8 77 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0776 ordered_query2554 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_2071 :
    rowColumnCheck integerGrams directData pair0511 2071 = true :=
  row_decoded_column integerGrams directData pair0511 pair2071 2071 pair_query2071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2071 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511
    pair2071 8 11 47 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0511.permutations pair_query2071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0511 pair2071 511 2071 128 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2071 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 50 11 85 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0583 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 50 47 11 213 3 1 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0586 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 47 50 8 213 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0784 ordered_query3358 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 50 47 8 85 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0787 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0511_2089 :
    rowColumnCheck integerGrams directData pair0511 2089 = true :=
  row_decoded_column integerGrams directData pair0511 pair2089 2089 pair_query2089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair2089 8 11 48 49 0 0 0 0 0 pair_query0511.permutations pair_query2089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair2089 511 2089 128 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2089 holo_map128 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    48 49 11 93 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 49 48 11 221 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 49 8 221 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0785 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 48 8 93 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0786 ordered_query3224 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0511_2226 :
    rowColumnCheck integerGrams directData pair0511 2226 = true :=
  row_decoded_column integerGrams directData pair0511 pair2226 2226 pair_query2226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2226 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511
    pair2226 8 11 57 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0511.permutations pair_query2226.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0511 pair2226 511 2226 128 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2226 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 60 11 84 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0593 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 60
    57 11 212 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0596 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 57 60 8 212 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0794
    ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60 57 8 84 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0797 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0511_2234 :
    rowColumnCheck integerGrams directData pair0511 2234 = true :=
  row_decoded_column integerGrams directData pair0511 pair2234 2234 pair_query2234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0511 pair2234 8 11 58 59 0 0 0 0 0 pair_query0511.permutations pair_query2234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0511 pair2234 511 2234 128 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2234 holo_map128 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    58 59 11 92 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query3964 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 59 58 11 220 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query3897 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 58 59 8 220 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0795 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 58 8 92 3 4 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0796 ordered_query3894 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_0004 :
    rowColumnCheck integerGrams directData pair0512 4 = true :=
  row_decoded_column integerGrams directData pair0512 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair0004 8 12 0 4 0 0 0 0 0 pair_query0512.permutations pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair0004 512 4 4 1 10 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 4 12
    68 1 10 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0420 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 4 0 12 64 1 20 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0800 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 0 4 8 64 1 10 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 0 8 68 1 30 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1200 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_0071 :
    rowColumnCheck integerGrams directData pair0512 71 = true :=
  row_decoded_column integerGrams directData pair0512 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair0071 8 12 1 5 0 0 0 0 0 pair_query0512.permutations pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair0071 512 71 4 1 10 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 5 12
    76 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 5 1 12 72 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0561 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 1 5 8 72 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 1 8 76 2 24 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_0137 :
    rowColumnCheck integerGrams directData pair0512 137 = true :=
  row_decoded_column integerGrams directData pair0512 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair0137 8 12 2 6 0 0 0 0 0 pair_query0512.permutations pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair0137 512 137 4 1 10 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 6
    12 204 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 6 2 12 200 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 6 8 200 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 2 8 204 2 24 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query0142 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_0202 :
    rowColumnCheck integerGrams directData pair0512 202 = true :=
  row_decoded_column integerGrams directData pair0512 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair0202 8 12 3 7 0 0 0 0 0 pair_query0512.permutations pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair0202 512 202 4 1 10 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 7
    12 196 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0539 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 7 3 12 192 2 20 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0561 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 7 8 192 2 10 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 3 8 196 2 24 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query0209 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_0512 :
    rowColumnCheck integerGrams directData pair0512 512 = true :=
  row_decoded_column integerGrams directData pair0512 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0512 23865452385123749400000000000 16 4 (34602567905933968974342489180 +
    (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512
    pair0512 8 12 8 12 34602567905933968974342489180 38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080 pair_query0512.permutations pair_query0512.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0512 pair0512 512 512 4 1 10 10 20 1 1 34602567905933968974342489180 34602567905933968974342489180 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0512 holo_map004 holo_dim1
    holo_nums1 entry_holo1_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 12 12 0 0 8 12 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 8 12 4 1 20 20 40 1
    1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0820
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 12 8 4 1 30 30 40 1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 8 8 0 0 12 8 67 1 1 38385303990768259414284475080
    38385303990768259414284475080 IntegerQuarticData.mixed0 ordered_query0816 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0812 (by decide +kernel) ))
    scalar047_04)

theorem coefficient_0512_0571 :
    rowColumnCheck integerGrams directData pair0512 571 = true :=
  row_decoded_column integerGrams directData pair0512 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0571 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair0571 8 12 9 13 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair0571 512 571 4 1 10 11 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 13 12 8 1 2 13 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    13 9 12 12 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0549 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 13 8 12 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0813
    ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 9 8 8 1 3 12 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0817 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0132
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_0629 :
    rowColumnCheck integerGrams directData pair0512 629 = true :=
  row_decoded_column integerGrams directData pair0512 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0629 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair0629 8 12 10 14 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair0629 512 629 4 1 10 12 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 14 12 136 1 2 13 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    14 10 12 140 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0550 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 14 8 140 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0814
    ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 10 8 136 1 3 12 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0818 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0132
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_0686 :
    rowColumnCheck integerGrams directData pair0512 686 = true :=
  row_decoded_column integerGrams directData pair0512 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0686 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair0686 8 12 11 15 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair0686 512 686 4 1 10 13 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 15 12 128 1 2 13 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    15 11 12 132 2 20 21 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0551 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 15 8 132 2 24 25 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0815
    ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 11 8 128 1 3 12 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0819 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0132
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_0956 :
    rowColumnCheck integerGrams directData pair0512 956 = true :=
  row_decoded_column integerGrams directData pair0512 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair0956 8 12 16 20 0 0 0 0 0 pair_query0512.permutations pair_query0956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair0956 512 956 4 1 10 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0956 holo_map004 holo_dim1 holo_nums1 entry_holo1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 20
    12 70 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 20 16 12 66 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0234
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 20 8 66 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0820 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 20 16 8 70 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query1080 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_1198 :
    rowColumnCheck integerGrams directData pair0512 1198 = true :=
  row_decoded_column integerGrams directData pair0512 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1198 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair1198 8 12 21 22 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair1198 512 1198 4 1 10 14 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 22 12 2 1 5 16 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0557 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 22 21 12 6 2 8 18 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0558 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 21 22 8 6 2 9 19 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275)
    IntegerQuarticData.mixed2 ordered_query0825 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 21 8 2 1 6 15 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0826 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0255 (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_1292 :
    rowColumnCheck integerGrams directData pair0512 1292 = true :=
  row_decoded_column integerGrams directData pair0512 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair1292 8 12 23 27 0 0 0 0 0 pair_query0512.permutations pair_query1292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair1292 512 1292 4 1 10 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1292 holo_map004 holo_dim1 holo_nums1 entry_holo1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23
    27 12 102 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query1821 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 23 12 98 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 27 8 98 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0827 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27 23 8 102 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query1549 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_1499 :
    rowColumnCheck integerGrams directData pair0512 1499 = true :=
  row_decoded_column integerGrams directData pair0512 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1499 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair1499 8 12 28 29 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair1499 512 1499 4 1 10 15 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 29 12 34 1 5 16 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0564 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 29 28 12 38 2 8 18 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0565 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 28 29 8 38 2 9 19 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275)
    IntegerQuarticData.mixed2 ordered_query0832 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    29 28 8 34 1 6 15 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0833 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0255 (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_1579 :
    rowColumnCheck integerGrams directData pair0512 1579 = true :=
  row_decoded_column integerGrams directData pair0512 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair1579 8 12 30 34 0 0 0 0 0 pair_query0512.permutations pair_query1579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair1579 512 1579 4 1 10 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1579 holo_map004 holo_dim1 holo_nums1 entry_holo1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30
    34 12 100 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 30 12 96 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query2022 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 34 8 96 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0834 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34 30 8 100 2 9 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query0838 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_1751 :
    rowColumnCheck integerGrams directData pair0512 1751 = true :=
  row_decoded_column integerGrams directData pair0512 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1751 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair1751 8 12 35 36 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair1751 512 1751 4 1 10 16 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 36 12 32 1 5 16 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0571 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 36 35 12 36 2 8 18 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0572 ordered_query2357 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 35 36 8 36 2 9 19 28 1 1 (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0839 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 36 35 8 32 1 6 15 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0840 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0255 (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_1817 :
    rowColumnCheck integerGrams directData pair0512 1817 = true :=
  row_decoded_column integerGrams directData pair0512 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair1817 8 12 37 41 0 0 0 0 0 pair_query0512.permutations pair_query1817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair1817 512 1817 4 1 10 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1817 holo_map004 holo_dim1 holo_nums1 entry_holo1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37
    41 12 69 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 37 12 65 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 41 8 65 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 37 8 69 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query2487 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_1954 :
    rowColumnCheck integerGrams directData pair0512 1954 = true :=
  row_decoded_column integerGrams directData pair0512 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1954 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair1954 8 12 42 43 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair1954 512 1954 4 1 10 17 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 43 12 1 1 5 16 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0578 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 43 42 12 5 2 8 18 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0579 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 43 8 5 2 9 19 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275)
    IntegerQuarticData.mixed2 ordered_query0846 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 42 8 1 1 6 15 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0847 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0255 (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_2072 :
    rowColumnCheck integerGrams directData pair0512 2072 = true :=
  row_decoded_column integerGrams directData pair0512 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair2072 8 12 47 51 0 0 0 0 0 pair_query0512.permutations pair_query2072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair2072 512 2072 4 1 10 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2072 holo_map004 holo_dim1 holo_nums1 entry_holo1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47
    51 12 85 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 47 12 81 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 51 8 81 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 47 8 85 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query3157 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_2159 :
    rowColumnCheck integerGrams directData pair0512 2159 = true :=
  row_decoded_column integerGrams directData pair0512 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2159 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair2159 8 12 52 53 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair2159 512 2159 4 1 10 18 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 53 12 17 1 5 16 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0588 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 53 52 12 21 2 8 18 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0589 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 53 8 21 2 9 19 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275)
    IntegerQuarticData.mixed2 ordered_query0856 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    53 52 8 17 1 6 15 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0857 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0255 (by decide +kernel) )) scalar065_11)

theorem coefficient_0512_2227 :
    rowColumnCheck integerGrams directData pair0512 2227 = true :=
  row_decoded_column integerGrams directData pair0512 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0512 pair2227 8 12 57 61 0 0 0 0 0 pair_query0512.permutations pair_query2227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0512 pair2227 512 2227 4 1 10 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2227 holo_map004 holo_dim1 holo_nums1 entry_holo1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57
    61 12 84 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0593 ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 57 12 80 2 8 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 61 8 80 2 1 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0861 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 57 8 84 2 9 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query0865 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0512_2264 :
    rowColumnCheck integerGrams directData pair0512 2264 = true :=
  row_decoded_column integerGrams directData pair0512 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2264 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0512 pair2264 8 12 62 63 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0512.permutations
    pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData pair0512 pair2264 512 2264 4 1 10 19 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0512
    pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 63 12 16 1 5 16 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0598 ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 63 62 12 20 2 8 18 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0599 ordered_query4166 First066Data.first066_mixed_map020
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 63 8 20 2 9 19 28 1 1 (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0866 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 62 8 16 1 6 15 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0867 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0255 (by decide +kernel) )) scalar065_11)

theorem coefficient_0513_0005 :
    rowColumnCheck integerGrams directData pair0513 5 = true :=
  row_decoded_column integerGrams directData pair0513 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair0005 8 13 0 5 0 0 0 0 0 pair_query0513.permutations pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair0005 513 5 12 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 5 13
    68 1 10 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0421 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 5 0 13 72 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 0 5 8 72 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0871 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 0 8 68 1 31 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_0070 :
    rowColumnCheck integerGrams directData pair0513 70 = true :=
  row_decoded_column integerGrams directData pair0513 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair0070 8 13 1 4 0 0 0 0 0 pair_query0513.permutations pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair0070 513 70 12 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 4
    13 76 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 4 1 13 64 1 20 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0801 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 4 8 64 1 11 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 1 8 76 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query0075 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_0138 :
    rowColumnCheck integerGrams directData pair0513 138 = true :=
  row_decoded_column integerGrams directData pair0513 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0138 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513
    pair0138 8 13 2 7 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0513.permutations pair_query0138.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0513 pair0138 513 138 12 2 10 8 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0138 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 7 13 204 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 2 13 192 2 20 8 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 7 8 192 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0477
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 2 8 204 2 26 1 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_01)

theorem coefficient_0513_0201 :
    rowColumnCheck integerGrams directData pair0513 201 = true :=
  row_decoded_column integerGrams directData pair0513 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0201 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0513 pair0201 8 13 3 6 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0513.permutations
    pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData pair0513 pair0201 513 201 12 2 10 9 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0513
    pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 6 13 196 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0539 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    6 3 13 200 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0542 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 6 8 200 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0874 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    6 3 8 196 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0877 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_0513_0513 :
    rowColumnCheck integerGrams directData pair0513 513 = true :=
  row_decoded_column integerGrams directData pair0513 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0513 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0513 pair0513 8 13 8 13 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0513.permutations
    pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData pair0513 pair0513 513 513 12 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0513
    pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 13 13 0 0 8 13 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0549 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 13 8 13 12 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 13 8 12 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0879 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    13 8 8 0 0 13 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0884 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0879 (by decide +kernel) )) scalar047_03)

theorem coefficient_0513_0570 :
    rowColumnCheck integerGrams directData pair0513 570 = true :=
  row_decoded_column integerGrams directData pair0513 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0570 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0513 pair0570 8 13 9 12 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0513.permutations
    pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData pair0513 pair0570 513 570 12 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0513
    pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 12 13 8 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    12 9 13 4 1 20 21 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0548 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0821 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 12 8 4 1 31 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0880
    ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 9 8 8 1 13 12 40 1 1
    56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532
    (by decide +kernel) )) scalar047_02)

theorem coefficient_0513_0630 :
    rowColumnCheck integerGrams directData pair0513 630 = true :=
  row_decoded_column integerGrams directData pair0513 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0630 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair0630 8 13 10 15 0 0 0 0 0 pair_query0513.permutations pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair0630 513 630 12 2 10 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    15 13 136 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 15 10 13 132 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 15 8 132 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0881 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 10 8 136 1 23 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_0685 :
    rowColumnCheck integerGrams directData pair0513 685 = true :=
  row_decoded_column integerGrams directData pair0513 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair0685 8 13 11 14 0 0 0 0 0 pair_query0513.permutations pair_query0685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair0685 513 685 12 2 10 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0685 holo_map012 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    14 13 128 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 14 11 13 140 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 14 8 140 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 11 8 128 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_1006 :
    rowColumnCheck integerGrams directData pair0513 1006 = true :=
  row_decoded_column integerGrams directData pair0513 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair1006 8 13 17 20 0 0 0 0 0 pair_query0513.permutations pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair1006 513 1006 12 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 17
    20 13 78 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 17 13 66 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 20 8 66 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 17 8 78 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0891 ordered_query1147 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_1335 :
    rowColumnCheck integerGrams directData pair0513 1335 = true :=
  row_decoded_column integerGrams directData pair0513 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair1335 8 13 24 27 0 0 0 0 0 pair_query0513.permutations pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair1335 513 1335 12 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 24
    27 13 110 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 24 13 98 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 27 8 98 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 24 8 110 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0898 ordered_query1616 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_1615 :
    rowColumnCheck integerGrams directData pair0513 1615 = true :=
  row_decoded_column integerGrams directData pair0513 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1615 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair1615 8 13 31 34 0 0 0 0 0 pair_query0513.permutations pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair1615 513 1615 12 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 31
    34 13 108 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 31 13 96 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 34 8 96 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 31 8 108 3 6 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query0905 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_1846 :
    rowColumnCheck integerGrams directData pair0513 1846 = true :=
  row_decoded_column integerGrams directData pair0513 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1846 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair1846 8 13 38 41 0 0 0 0 0 pair_query0513.permutations pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair1846 513 1846 12 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 38
    41 13 77 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 38 13 65 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 41 8 65 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0909 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 38 8 77 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0912 ordered_query2554 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_2091 :
    rowColumnCheck integerGrams directData pair0513 2091 = true :=
  row_decoded_column integerGrams directData pair0513 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair2091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair2091 8 13 48 51 0 0 0 0 0 pair_query0513.permutations pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair2091 513 2091 12 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 48
    51 13 93 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 48 13 81 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 51 8 81 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 48 8 93 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0922 ordered_query3224 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0513_2236 :
    rowColumnCheck integerGrams directData pair0513 2236 = true :=
  row_decoded_column integerGrams directData pair0513 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair2236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0513 pair2236 8 13 58 61 0 0 0 0 0 pair_query0513.permutations pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0513 pair2236 513 2236 12 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0513 pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 58
    61 13 92 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 58 13 80 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 61 8 80 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0929 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 58 8 92 3 6 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query0932 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_0006 :
    rowColumnCheck integerGrams directData pair0514 6 = true :=
  row_decoded_column integerGrams directData pair0514 pair0006 6 pair_query0006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair0006 8 14 0 6 0 0 0 0 0 pair_query0514.permutations pair_query0006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair0006 514 6 140 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0006 holo_map140 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 6
    14 68 1 10 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 6 0 14 200 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 6 8 200 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 0 8 68 1 32 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
