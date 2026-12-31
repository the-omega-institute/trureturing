/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch002.coefficient_0514_0073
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0514_0073 :
    rowColumnCheck integerGrams directData pair0514 73 = true :=
  row_decoded_column integerGrams directData pair0514 pair0073 73 pair_query0073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0073 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0514 pair0073 8 14 1 7 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0514.permutations
    pair_query0073.permutations (row_hnum_of_cached_queries integerGrams directData pair0514 pair0073 514 73 140 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0514
    pair_query0073 holo_map140 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 7 14 76 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0537 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    7 1 14 192 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0543 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 7 8 192 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0939 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    7 1 8 76 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0945 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0729 (by decide +kernel) )) scalar047_00)

theorem coefficient_0514_0135 :
    rowColumnCheck integerGrams directData pair0514 135 = true :=
  row_decoded_column integerGrams directData pair0514 pair0135 135 pair_query0135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair0135 8 14 2 4 0 0 0 0 0 pair_query0514.permutations pair_query0135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair0135 514 135 140 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0135 holo_map140 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 4
    14 204 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 4 2 14 64 1 20 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0802 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 4 8 64 1 12 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 2 8 204 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0142 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_0200 :
    rowColumnCheck integerGrams directData pair0514 200 = true :=
  row_decoded_column integerGrams directData pair0514 pair0200 200 pair_query0200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0200 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514
    pair0200 8 14 3 5 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0514.permutations pair_query0200.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0514 pair0200 514 200 140 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0200 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 5 14 196 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 3 14 72 2 20 9 28 (-1) 1
    (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 5 8 72 2 18 25 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0343
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 3 8 196 2 26 1 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_01)

theorem coefficient_0514_0514 :
    rowColumnCheck integerGrams directData pair0514 514 = true :=
  row_decoded_column integerGrams directData pair0514 pair0514 514 pair_query0514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0514 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0514 pair0514 8 14 8 14 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0514.permutations
    pair_query0514.permutations (row_hnum_of_cached_queries integerGrams directData pair0514 pair0514 514 514 140 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0514
    pair_query0514 holo_map140 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 14 14 0 0 8 14 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0550 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 14 8 14 140 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 14 8 140 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0946 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    14 8 8 0 0 14 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0952 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0946 (by decide +kernel) )) scalar047_03)

theorem coefficient_0514_0573 :
    rowColumnCheck integerGrams directData pair0514 573 = true :=
  row_decoded_column integerGrams directData pair0514 pair0573 573 pair_query0573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0573 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair0573 8 14 9 15 0 0 0 0 0 pair_query0514.permutations pair_query0573.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair0573 514 573 140 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0573 holo_map140 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    9 15 14 8 1 2 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 15 9 14 132 2 20 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 15 8 132 2 26 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 9 8 8 1 23 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_0627 :
    rowColumnCheck integerGrams directData pair0514 627 = true :=
  row_decoded_column integerGrams directData pair0514 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0627 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0514 pair0627 8 14 10 12 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0514.permutations
    pair_query0627.permutations (row_hnum_of_cached_queries integerGrams directData pair0514 pair0627 514 627 140 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0514
    pair_query0627 holo_map140 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 12 14 136 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    12 10 14 4 1 20 22 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0548 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0822 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 12 8 4 1 32 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0948
    ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 10 8 136 1 13 12 40 1 1
    56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532
    (by decide +kernel) )) scalar047_02)

theorem coefficient_0514_0684 :
    rowColumnCheck integerGrams directData pair0514 684 = true :=
  row_decoded_column integerGrams directData pair0514 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair0684 8 14 11 13 0 0 0 0 0 pair_query0514.permutations pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair0684 514 684 140 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    11 13 14 128 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 13 11 14 12 2 20 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 13 8 12 2 26 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 11 8 128 1 23 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_1055 :
    rowColumnCheck integerGrams directData pair0514 1055 = true :=
  row_decoded_column integerGrams directData pair0514 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1055 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair1055 8 14 18 20 0 0 0 0 0 pair_query0514.permutations pair_query1055.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair1055 514 1055 140 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1055 holo_map140 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 18
    20 14 206 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 18 14 66 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 20 8 66 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0956 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 18 8 206 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0958 ordered_query1214 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_1377 :
    rowColumnCheck integerGrams directData pair0514 1377 = true :=
  row_decoded_column integerGrams directData pair0514 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair1377 8 14 25 27 0 0 0 0 0 pair_query0514.permutations pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair1377 514 1377 140 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25
    27 14 238 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 25 14 98 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 27 8 98 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 25 8 238 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0965 ordered_query1683 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_1650 :
    rowColumnCheck integerGrams directData pair0514 1650 = true :=
  row_decoded_column integerGrams directData pair0514 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1650 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair1650 8 14 32 34 0 0 0 0 0 pair_query0514.permutations pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair1650 514 1650 140 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 32
    34 14 236 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 32 14 96 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 34 8 96 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0970 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 32 8 236 3 6 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query0972 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_1874 :
    rowColumnCheck integerGrams directData pair0514 1874 = true :=
  row_decoded_column integerGrams directData pair0514 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair1874 8 14 39 41 0 0 0 0 0 pair_query0514.permutations pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair1874 514 1874 140 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 39
    41 14 205 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 39 14 65 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 41 8 65 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0977 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 39 8 205 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0979 ordered_query2621 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_2109 :
    rowColumnCheck integerGrams directData pair0514 2109 = true :=
  row_decoded_column integerGrams directData pair0514 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair2109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair2109 8 14 49 51 0 0 0 0 0 pair_query0514.permutations pair_query2109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair2109 514 2109 140 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query2109 holo_map140 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49
    51 14 221 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 49 14 81 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 51 8 81 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0987 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 49 8 221 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0989 ordered_query3291 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0514_2244 :
    rowColumnCheck integerGrams directData pair0514 2244 = true :=
  row_decoded_column integerGrams directData pair0514 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair2244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0514 pair2244 8 14 59 61 0 0 0 0 0 pair_query0514.permutations pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0514 pair2244 514 2244 140 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0514 pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 59
    61 14 220 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 59 14 80 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 61 8 80 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0997 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 59 8 220 3 6 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query0999 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_0007 :
    rowColumnCheck integerGrams directData pair0515 7 = true :=
  row_decoded_column integerGrams directData pair0515 pair0007 7 pair_query0007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair0007 8 15 0 7 0 0 0 0 0 pair_query0515.permutations pair_query0007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair0007 515 7 132 2 10 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0007 holo_map132 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 7
    15 68 1 10 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 7 0 15 192 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0560 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 7 8 192 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 0 8 68 1 33 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_0072 :
    rowColumnCheck integerGrams directData pair0515 72 = true :=
  row_decoded_column integerGrams directData pair0515 pair0072 72 pair_query0072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0072 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515
    pair0072 8 15 1 6 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0515.permutations pair_query0072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0515 pair0072 515 72 132 2 10 9 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0072 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 6 15 76 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 1 15 200 2 20 8 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0542 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 6 8 200 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0410
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 1 8 76 2 27 1 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_01)

theorem coefficient_0515_0136 :
    rowColumnCheck integerGrams directData pair0515 136 = true :=
  row_decoded_column integerGrams directData pair0515 pair0136 136 pair_query0136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0136 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0515 pair0136 8 15 2 5 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0515.permutations
    pair_query0136.permutations (row_hnum_of_cached_queries integerGrams directData pair0515 pair0136 515 136 132 2 10 8 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0515
    pair_query0136 holo_map132 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 5 15 204 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0538 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    5 2 15 72 2 20 8 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0541 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 5 8 72 2 19 25 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1007
    ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 2 8 204 2 27 1 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1010 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0515_0199 :
    rowColumnCheck integerGrams directData pair0515 199 = true :=
  row_decoded_column integerGrams directData pair0515 pair0199 199 pair_query0199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair0199 8 15 3 4 0 0 0 0 0 pair_query0515.permutations pair_query0199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair0199 515 199 132 2 10 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0199 holo_map132 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 4
    15 196 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0539 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 4 3 15 64 1 20 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0803 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 4 8 64 1 13 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 3 8 196 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0209 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_0515 :
    rowColumnCheck integerGrams directData pair0515 515 = true :=
  row_decoded_column integerGrams directData pair0515 pair0515 515 pair_query0515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0515 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0515 pair0515 8 15 8 15 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0515.permutations
    pair_query0515.permutations (row_hnum_of_cached_queries integerGrams directData pair0515 pair0515 515 515 132 2 10 10 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0515
    pair_query0515 holo_map132 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 15 15 0 0 8 15 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0551 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 15 8 15 132 2 20 20 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 15 8 132 2 25 25 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1013 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    15 8 8 0 0 15 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1020 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1013 (by decide +kernel) )) scalar047_03)

theorem coefficient_0515_0572 :
    rowColumnCheck integerGrams directData pair0515 572 = true :=
  row_decoded_column integerGrams directData pair0515 pair0572 572 pair_query0572.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0572 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair0572 8 15 9 14 0 0 0 0 0 pair_query0515.permutations pair_query0572.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair0572 515 572 132 2 10 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0572 holo_map132 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    9 14 15 8 1 2 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 14 9 15 140 2 20 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 14 8 140 2 27 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 9 8 8 1 33 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_0628 :
    rowColumnCheck integerGrams directData pair0515 628 = true :=
  row_decoded_column integerGrams directData pair0515 pair0628 628 pair_query0628.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0628 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair0628 8 15 10 13 0 0 0 0 0 pair_query0515.permutations pair_query0628.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair0628 515 628 132 2 10 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0628 holo_map132 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    10 13 15 136 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 13 10 15 12 2 20 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 13 8 12 2 27 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 10 8 136 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_0683 :
    rowColumnCheck integerGrams directData pair0515 683 = true :=
  row_decoded_column integerGrams directData pair0515 pair0683 683 pair_query0683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0683 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0515 pair0683 8 15 11 12 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0515.permutations
    pair_query0683.permutations (row_hnum_of_cached_queries integerGrams directData pair0515 pair0683 515 683 132 2 10 11 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0515
    pair_query0683 holo_map132 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 12 15 128 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    12 11 15 4 1 20 23 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0548 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0823 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 12 8 4 1 33 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1016
    ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 11 8 128 1 13 12 40 1 1
    56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532
    (by decide +kernel) )) scalar047_02)

theorem coefficient_0515_1103 :
    rowColumnCheck integerGrams directData pair0515 1103 = true :=
  row_decoded_column integerGrams directData pair0515 pair1103 1103 pair_query1103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair1103 8 15 19 20 0 0 0 0 0 pair_query0515.permutations pair_query1103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair1103 515 1103 132 2 10 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1103 holo_map132 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 19
    20 15 198 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 19 15 66 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 20 8 66 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 19 8 198 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1025 ordered_query1281 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_1418 :
    rowColumnCheck integerGrams directData pair0515 1418 = true :=
  row_decoded_column integerGrams directData pair0515 pair1418 1418 pair_query1418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair1418 8 15 26 27 0 0 0 0 0 pair_query0515.permutations pair_query1418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair1418 515 1418 132 2 10 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1418 holo_map132 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 26
    27 15 230 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 26 15 98 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 27 8 98 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 26 8 230 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1750 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_1684 :
    rowColumnCheck integerGrams directData pair0515 1684 = true :=
  row_decoded_column integerGrams directData pair0515 pair1684 1684 pair_query1684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair1684 8 15 33 34 0 0 0 0 0 pair_query0515.permutations pair_query1684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair1684 515 1684 132 2 10 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1684 holo_map132 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 33
    34 15 228 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 33 15 96 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 34 8 96 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 33 8 228 3 6 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1039 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_1901 :
    rowColumnCheck integerGrams directData pair0515 1901 = true :=
  row_decoded_column integerGrams directData pair0515 pair1901 1901 pair_query1901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair1901 8 15 40 41 0 0 0 0 0 pair_query0515.permutations pair_query1901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair1901 515 1901 132 2 10 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1901 holo_map132 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 40
    41 15 197 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 40 15 65 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 41 8 65 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 40 8 197 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1046 ordered_query2688 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_2126 :
    rowColumnCheck integerGrams directData pair0515 2126 = true :=
  row_decoded_column integerGrams directData pair0515 pair2126 2126 pair_query2126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair2126 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair2126 8 15 50 51 0 0 0 0 0 pair_query0515.permutations pair_query2126.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair2126 515 2126 132 2 10 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query2126 holo_map132 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 50
    51 15 213 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 50 15 81 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 51 8 81 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 50 8 213 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1056 ordered_query3358 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0515_2251 :
    rowColumnCheck integerGrams directData pair0515 2251 = true :=
  row_decoded_column integerGrams directData pair0515 pair2251 2251 pair_query2251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair2251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0515 pair2251 8 15 60 61 0 0 0 0 0 pair_query0515.permutations pair_query2251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0515 pair2251 515 2251 132 2 10 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0515 pair_query2251 holo_map132 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 60
    61 15 212 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 60 15 80 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 61 8 80 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 60 8 212 3 6 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1066 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0516_0021 :
    rowColumnCheck integerGrams directData pair0516 21 = true :=
  row_decoded_column integerGrams directData pair0516 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0021 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0516 pair0021 8 16 0 21 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0516.permutations
    pair_query0021.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair0021 516 21 70 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query0021 holo_map070 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 21 16 68 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 0 16 2 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0557 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 21 8 2 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 21 0 8 68 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1093 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) )) scalar030_05)

theorem coefficient_0516_0280 :
    rowColumnCheck integerGrams directData pair0516 280 = true :=
  row_decoded_column integerGrams directData pair0516 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0280 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0516 pair0280 8 16 4 22 0 0 0 0 0 pair_query0516.permutations pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0516 pair0280 516 280 70 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4
    22 16 64 1 20 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 22 4 16 6 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 4 22 8 6 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1076 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 4 8 64 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )) scalar065_10)

theorem coefficient_0516_0516 :
    rowColumnCheck integerGrams directData pair0516 516 = true :=
  row_decoded_column integerGrams directData pair0516 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0516 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0516
    pair0516 8 16 8 16 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0516.permutations pair_query0516.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0516 pair0516 516 516 70 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0516 holo_map070 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 16 16 0 0 8 16 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 8 16 70 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0552 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 8 16 8 70 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1080 ordered_query1080 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 8 8 0 0 16 8 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1080 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0516_0575 :
    rowColumnCheck integerGrams directData pair0516 575 = true :=
  row_decoded_column integerGrams directData pair0516 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0575 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0516 pair0575 8 16 9 17 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0516.permutations
    pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair0575 516 575 70 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 17 16 8 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 9 16 78 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0553 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 17 8 78 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1081
    ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 9 8 8 1 4 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0172
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0516_0633 :
    rowColumnCheck integerGrams directData pair0516 633 = true :=
  row_decoded_column integerGrams directData pair0516 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0633 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0516 pair0633 8 16 10 18 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0516.permutations
    pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair0633 516 633 70 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 18 16 136 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    18 10 16 206 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0554 ordered_query0686 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 10 18 8 206 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1082
    ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 10 8 136 1 4 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0172
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0516_0690 :
    rowColumnCheck integerGrams directData pair0516 690 = true :=
  row_decoded_column integerGrams directData pair0516 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0690 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0516 pair0690 8 16 11 19 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0516.permutations
    pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair0690 516 690 70 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 19 16 128 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    19 11 16 198 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0555 ordered_query0753 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 11 19 8 198 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1083
    ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 11 8 128 1 4 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0172
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0516_0746 :
    rowColumnCheck integerGrams directData pair0516 746 = true :=
  row_decoded_column integerGrams directData pair0516 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0516 pair0746 8 16 12 20 0 0 0 0 0 pair_query0516.permutations pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0516 pair0746 516 746 70 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    20 16 4 1 20 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 20 12 16 66 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query0820 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 12 20 8 66 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1084 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 12 8 4 1 4 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )) scalar065_10)

theorem coefficient_0516_1300 :
    rowColumnCheck integerGrams directData pair0516 1300 = true :=
  row_decoded_column integerGrams directData pair0516 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0516 pair1300 8 16 23 35 0 0 0 0 0 pair_query0516.permutations pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0516 pair1300 516 1300 70 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23
    35 16 102 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query2361 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 23 16 32 1 5 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23 35 8 32 1 30 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 35 23 8 102 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1107 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0516_1467 :
    rowColumnCheck integerGrams directData pair0516 1467 = true :=
  row_decoded_column integerGrams directData pair0516 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1467 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0516
    pair1467 8 16 27 36 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0516.permutations pair_query1467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0516 pair1467 516 1467 70 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1467 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27 36 16 98 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0563 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 36 27 16 36 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0572 ordered_query1825 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 27 36 8 36 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1099
    ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 36 27 8 98 2 20 19 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1108 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0516_1500 :
    rowColumnCheck integerGrams directData pair0516 1500 = true :=
  row_decoded_column integerGrams directData pair0516 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0516 pair1500 8 16 28 30 0 0 0 0 0 pair_query0516.permutations pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0516 pair1500 516 1500 70 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28
    30 16 34 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 30 28 16 100 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query1892 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 28 30 8 100 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1100 ordered_query2018
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 30 28 8 34 1 20 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1102 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )) scalar065_10)

theorem coefficient_0516_1542 :
    rowColumnCheck integerGrams directData pair0516 1542 = true :=
  row_decoded_column integerGrams directData pair0516 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1542 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0516 pair1542 8 16 29 34 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0516.permutations
    pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair1542 516 1542 70 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29 34 16 38 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0565 ordered_query2294 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    34 29 16 96 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0570 ordered_query1959 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 29 34 8 96 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1101 ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 34 29 8 38 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1106 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0516_1955 :
    rowColumnCheck integerGrams directData pair0516 1955 = true :=
  row_decoded_column integerGrams directData pair0516 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1955 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0516 pair1955 8 16 42 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0516.permutations
    pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair1955 516 1955 70 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 44 16 1 1 5 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0578 ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 44 42 16 71 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0580 ordered_query2830 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 42 44 8 71 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1114 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    44 42 8 1 1 7 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1116 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0295 (by decide +kernel) )) scalar063_03)

theorem coefficient_0516_2160 :
    rowColumnCheck integerGrams directData pair0516 2160 = true :=
  row_decoded_column integerGrams directData pair0516 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair2160 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0516 pair2160 8 16 52 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0516.permutations
    pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair2160 516 2160 70 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 54 16 17 1 5 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0588 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 54 52 16 87 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0590 ordered_query3500 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 52 54 8 87 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1124 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    54 52 8 17 1 7 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0295 (by decide +kernel) )) scalar063_03)

theorem coefficient_0516_2265 :
    rowColumnCheck integerGrams directData pair0516 2265 = true :=
  row_decoded_column integerGrams directData pair0516 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair2265 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0516 pair2265 8 16 62 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0516.permutations
    pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData pair0516 pair2265 516 2265 70 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0516
    pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 64 16 16 1 5 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0598 ordered_query4304 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 64 62 16 86 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0600 ordered_query4170 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 62 64 8 86 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1134 ordered_query4296 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 62 8 16 1 7 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1136 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0295 (by decide +kernel) )) scalar063_03)

theorem coefficient_0517_0087 :
    rowColumnCheck integerGrams directData pair0517 87 = true :=
  row_decoded_column integerGrams directData pair0517 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0087 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517
    pair0087 8 17 1 21 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0517.permutations pair_query0087.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0517 pair0087 517 87 78 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0087 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 21 17 76 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 1 17 2 1 5 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0557 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 1 21 8 2 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1140
    ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 1 8 76 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0517_0342 :
    rowColumnCheck integerGrams directData pair0517 342 = true :=
  row_decoded_column integerGrams directData pair0517 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0342 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517 pair0342 8 17 5 22 0 0 0 0 0 pair_query0517.permutations pair_query0342.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0517 pair0342 517 342 78 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0342 holo_map078 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5
    22 17 72 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 22 5 17 6 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5 22 8 6 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1144 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 5 8 72 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0517_0517 :
    rowColumnCheck integerGrams directData pair0517 517 = true :=
  row_decoded_column integerGrams directData pair0517 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0517 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0517 pair0517 8 17 8 17 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0517.permutations
    pair_query0517.permutations (row_hnum_of_cached_queries integerGrams directData pair0517 pair0517 517 517 78 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0517
    pair_query0517 holo_map078 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 17 17 0 0 8 17 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0553 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 17 8 17 78 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0553 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 8 17 8 78 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1147 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    17 8 8 0 0 17 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1156 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1147 (by decide +kernel) )) scalar030_06)

theorem coefficient_0517_0574 :
    rowColumnCheck integerGrams directData pair0517 574 = true :=
  row_decoded_column integerGrams directData pair0517 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0574 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517
    pair0574 8 17 9 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0517.permutations pair_query0574.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0517 pair0574 517 574 78 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0574 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 16 17 8 1 2 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0545
    ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 9 17 70 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0552 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 17 9 16 8 70 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1148 ordered_query1080 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 9 8 8 1 14 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1155 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) )) scalar030_03)

theorem coefficient_0517_0634 :
    rowColumnCheck integerGrams directData pair0517 634 = true :=
  row_decoded_column integerGrams directData pair0517 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0634 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517 pair0634 8 17 10 19 0 0 0 0 0 pair_query0517.permutations pair_query0634.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0517 pair0634 517 634 78 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0634 holo_map078 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 19
    17 136 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 19 10 17 198 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 19 8 198 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1149 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 10 8 136 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0517_0689 :
    rowColumnCheck integerGrams directData pair0517 689 = true :=
  row_decoded_column integerGrams directData pair0517 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0689 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517 pair0689 8 17 11 18 0 0 0 0 0 pair_query0517.permutations pair_query0689.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0517 pair0689 517 689 78 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0689 holo_map078 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 18
    17 128 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 18 11 17 206 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 18 8 206 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1150 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 11 8 128 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0517_0800 :
    rowColumnCheck integerGrams directData pair0517 800 = true :=
  row_decoded_column integerGrams directData pair0517 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0800 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517 pair0800 8 17 13 20 0 0 0 0 0 pair_query0517.permutations pair_query0800.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0517 pair0800 517 800 78 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0800 holo_map078 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    20 17 12 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 13 17 66 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 13 20 8 66 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1152 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 13 8 12 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0517_1343 :
    rowColumnCheck integerGrams directData pair0517 1343 = true :=
  row_decoded_column integerGrams directData pair0517 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair1343 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517 pair1343 8 17 24 35 0 0 0 0 0 pair_query0517.permutations pair_query1343.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0517 pair1343 517 1343 78 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0517 pair_query1343 holo_map078 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 24 35
    17 110 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 24 17 32 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 35 8 32 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 35 24 8 110 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1174 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0517_1501 :
    rowColumnCheck integerGrams directData pair0517 1501 = true :=
  row_decoded_column integerGrams directData pair0517 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair1501 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0517 pair1501 8 17 28 31 0 0 0 0 0 pair_query0517.permutations pair_query1501.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0517 pair1501 517 1501 78 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0517 pair_query1501 holo_map078 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 31
    17 34 1 5 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 31 28 17 108 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 31 8 108 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1167 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 31 28 8 34 1 21 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) )) scalar065_10)

theorem coefficient_0518_0152 :
    rowColumnCheck integerGrams directData pair0518 152 = true :=
  row_decoded_column integerGrams directData pair0518 pair0152 152 pair_query0152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0152 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518
    pair0152 8 18 2 21 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0518.permutations pair_query0152.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0518 pair0152 518 152 206 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0152 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 21 18 204 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 2 18 2 1 5 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0557 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 2 21 8 2 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1208
    ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 2 8 204 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0518_0403 :
    rowColumnCheck integerGrams directData pair0518 403 = true :=
  row_decoded_column integerGrams directData pair0518 pair0403 403 pair_query0403.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0403 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518 pair0403 8 18 6 22 0 0 0 0 0 pair_query0518.permutations pair_query0403.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0518 pair0403 518 403 206 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0403 holo_map206 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6
    22 18 200 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 22 6 18 6 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 6 22 8 6 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1212 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 6 8 200 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0518_0518 :
    rowColumnCheck integerGrams directData pair0518 518 = true :=
  row_decoded_column integerGrams directData pair0518 pair0518 518 pair_query0518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0518 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0518 pair0518 8 18 8 18 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0518.permutations
    pair_query0518.permutations (row_hnum_of_cached_queries integerGrams directData pair0518 pair0518 518 518 206 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0518
    pair_query0518 holo_map206 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 18 18 0 0 8 18 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0554 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 18 8 18 206 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0554 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 8 18 8 206 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1214 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    18 8 8 0 0 18 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1224 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1214 (by decide +kernel) )) scalar030_06)

theorem coefficient_0518_0577 :
    rowColumnCheck integerGrams directData pair0518 577 = true :=
  row_decoded_column integerGrams directData pair0518 pair0577 577 pair_query0577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518 pair0577 8 18 9 19 0 0 0 0 0 pair_query0518.permutations pair_query0577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0518 pair0577 518 577 206 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0577 holo_map206 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    19 18 8 1 2 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 19 9 18 198 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 19 8 198 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1215 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 9 8 8 1 24 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0518_0631 :
    rowColumnCheck integerGrams directData pair0518 631 = true :=
  row_decoded_column integerGrams directData pair0518 pair0631 631 pair_query0631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0631 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518
    pair0631 8 18 10 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0518.permutations pair_query0631.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0518 pair0631 518 631 206 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0631 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 16 18 136 1 2 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0546 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 10 18 70 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0552 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 10 16 8 70 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1080 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 10 8 136 1 14 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1222 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) )) scalar030_03)

theorem coefficient_0518_0688 :
    rowColumnCheck integerGrams directData pair0518 688 = true :=
  row_decoded_column integerGrams directData pair0518 pair0688 688 pair_query0688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0688 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518 pair0688 8 18 11 17 0 0 0 0 0 pair_query0518.permutations pair_query0688.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0518 pair0688 518 688 206 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0688 holo_map206 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    17 18 128 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 17 11 18 78 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 17 8 78 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1217 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 11 8 128 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0518_0853 :
    rowColumnCheck integerGrams directData pair0518 853 = true :=
  row_decoded_column integerGrams directData pair0518 pair0853 853 pair_query0853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518 pair0853 8 18 14 20 0 0 0 0 0 pair_query0518.permutations pair_query0853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0518 pair0853 518 853 206 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0853 holo_map206 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    20 18 140 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 14 18 66 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 20 8 66 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1220 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 14 8 140 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0518_1385 :
    rowColumnCheck integerGrams directData pair0518 1385 = true :=
  row_decoded_column integerGrams directData pair0518 pair1385 1385 pair_query1385.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair1385 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518 pair1385 8 18 25 35 0 0 0 0 0 pair_query0518.permutations pair_query1385.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0518 pair1385 518 1385 206 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0518 pair_query1385 holo_map206 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25
    35 18 238 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 25 18 32 1 5 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 35 8 32 1 32 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 35 25 8 238 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1241 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0518_1502 :
    rowColumnCheck integerGrams directData pair0518 1502 = true :=
  row_decoded_column integerGrams directData pair0518 pair1502 1502 pair_query1502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair1502 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0518 pair1502 8 18 28 32 0 0 0 0 0 pair_query0518.permutations pair_query1502.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0518 pair1502 518 1502 206 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0518 pair_query1502 holo_map206 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28
    32 18 34 1 5 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 28 18 236 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 32 8 236 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1234 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32 28 8 34 1 22 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )) scalar065_10)

theorem coefficient_0519_0216 :
    rowColumnCheck integerGrams directData pair0519 216 = true :=
  row_decoded_column integerGrams directData pair0519 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0216 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519
    pair0216 8 19 3 21 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0519.permutations pair_query0216.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0519 pair0216 519 216 198 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0216 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 21 19 196 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 3 19 2 1 5 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0557 ordered_query0220 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 3 21 8 2 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1276
    ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 3 8 196 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0519_0463 :
    rowColumnCheck integerGrams directData pair0519 463 = true :=
  row_decoded_column integerGrams directData pair0519 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0463 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519 pair0463 8 19 7 22 0 0 0 0 0 pair_query0519.permutations pair_query0463.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0519 pair0463 519 463 198 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0463 holo_map198 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7
    22 19 192 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 22 7 19 6 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query0488 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 7 22 8 6 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1280 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 7 8 192 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0519_0519 :
    rowColumnCheck integerGrams directData pair0519 519 = true :=
  row_decoded_column integerGrams directData pair0519 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0519 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0519 pair0519 8 19 8 19 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0519.permutations
    pair_query0519.permutations (row_hnum_of_cached_queries integerGrams directData pair0519 pair0519 519 519 198 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0519
    pair_query0519 holo_map198 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 19 19 0 0 8 19 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0555 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 19 8 19 198 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0555 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 8 19 8 198 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1281 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    19 8 8 0 0 19 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1292 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1281 (by decide +kernel) )) scalar030_06)

theorem coefficient_0519_0576 :
    rowColumnCheck integerGrams directData pair0519 576 = true :=
  row_decoded_column integerGrams directData pair0519 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0576 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519 pair0576 8 19 9 18 0 0 0 0 0 pair_query0519.permutations pair_query0576.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0519 pair0576 519 576 198 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0576 holo_map198 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    18 19 8 1 2 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 18 9 19 206 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query0622 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 9 18 8 206 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1282 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 9 8 8 1 34 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0519_0632 :
    rowColumnCheck integerGrams directData pair0519 632 = true :=
  row_decoded_column integerGrams directData pair0519 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0632 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519 pair0632 8 19 10 17 0 0 0 0 0 pair_query0519.permutations pair_query0632.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0519 pair0632 519 632 198 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0632 holo_map198 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    17 19 136 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 17 10 19 78 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 17 8 78 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1283 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 10 8 136 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1290 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0519_0687 :
    rowColumnCheck integerGrams directData pair0519 687 = true :=
  row_decoded_column integerGrams directData pair0519 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0687 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519
    pair0687 8 19 11 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0519.permutations pair_query0687.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0519 pair0687 519 687 198 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0687 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 16 19 128 1 2 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0547 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 11 19 70 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0552 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 11 16 8 70 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1284 ordered_query1080 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 11 8 128 1 14 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1289 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) )) scalar030_03)

theorem coefficient_0519_0905 :
    rowColumnCheck integerGrams directData pair0519 905 = true :=
  row_decoded_column integerGrams directData pair0519 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0905 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519 pair0905 8 19 15 20 0 0 0 0 0 pair_query0519.permutations pair_query0905.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0519 pair0905 519 905 198 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0905 holo_map198 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    20 19 132 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 15 19 66 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 15 20 8 66 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1288 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 15 8 132 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1293 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0519_1426 :
    rowColumnCheck integerGrams directData pair0519 1426 = true :=
  row_decoded_column integerGrams directData pair0519 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair1426 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519 pair1426 8 19 26 35 0 0 0 0 0 pair_query0519.permutations pair_query1426.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0519 pair1426 519 1426 198 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0519 pair_query1426 holo_map198 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 26
    35 19 230 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 26 19 32 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 35 8 32 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1299 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 26 8 230 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1308 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0519_1503 :
    rowColumnCheck integerGrams directData pair0519 1503 = true :=
  row_decoded_column integerGrams directData pair0519 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair1503 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0519 pair1503 8 19 28 33 0 0 0 0 0 pair_query0519.permutations pair_query1503.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0519 pair1503 519 1503 198 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0519 pair_query1503 holo_map198 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28
    33 19 34 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2230 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 28 19 228 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 33 8 228 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1301 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 33 28 8 34 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1306 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_0022 :
    rowColumnCheck integerGrams directData pair0520 22 = true :=
  row_decoded_column integerGrams directData pair0520 pair0022 22 pair_query0022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair0022 8 20 0 22 0 0 0 0 0 pair_query0520.permutations pair_query0022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair0022 520 22 66 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0022 holo_map066 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0
    22 20 68 1 10 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 22 0 20 6 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 22 8 6 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1340 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 0 8 68 1 24 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_0279 :
    rowColumnCheck integerGrams directData pair0520 279 = true :=
  row_decoded_column integerGrams directData pair0520 pair0279 279 pair_query0279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0279 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0520 pair0279 8 20 4 21 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0520.permutations
    pair_query0279.permutations (row_hnum_of_cached_queries integerGrams directData pair0520 pair0279 520 279 66 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0520 pair_query0279 holo_map066 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 21 20 64 1 20 24 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0824 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 21 4 20 2 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0557 ordered_query0288 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 21 8 2 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 21 4 8 64 1 34 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1361 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) )) scalar030_02)

theorem coefficient_0520_0520 :
    rowColumnCheck integerGrams directData pair0520 520 = true :=
  row_decoded_column integerGrams directData pair0520 pair0520 520 pair_query0520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0520 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0520 pair0520 8 20 8 20 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0520.permutations
    pair_query0520.permutations (row_hnum_of_cached_queries integerGrams directData pair0520 pair0520 520 520 66 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0520
    pair_query0520 holo_map066 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 20 20 0 0 8 20 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0556 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 20 8 20 66 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0556 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 20 8 66 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1348 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    20 8 8 0 0 20 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1360 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1348 (by decide +kernel) )) scalar047_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
