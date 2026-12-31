/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch002.coefficient_0205_0142
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0205_0142 :
    rowColumnCheck integerGrams directData pair0205 142 = true :=
  row_decoded_column integerGrams directData pair0205 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0142 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0205 pair0142 3 10 2 11 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0205.permutations
    pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData pair0205 pair0142 205 142 76 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0205
    pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 11 10 8 1 30 32 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    11 2 10 68 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 11 3 68 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0672
    ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 2 3 8 1 22 20 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0681 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0900
    (by decide +kernel) )) scalar030_02)

theorem coefficient_0205_0205 :
    rowColumnCheck integerGrams directData pair0205 205 = true :=
  row_decoded_column integerGrams directData pair0205 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0205 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0205 pair0205 3 10 3 10 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0205.permutations
    pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData pair0205 pair0205 205 205 76 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0205
    pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 10 10 0 0 3 10 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0211 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 10 3 10 76 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 10 3 76 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0673 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    10 3 3 0 0 10 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0680 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0673 (by decide +kernel) )) scalar047_03)

theorem coefficient_0205_0271 :
    rowColumnCheck integerGrams directData pair0205 271 = true :=
  row_decoded_column integerGrams directData pair0205 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0271 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205
    pair0271 3 10 4 13 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0205.permutations pair_query0271.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0205 pair0271 205 271 76 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0271 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 13 10 132 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 4 10 200 2 9 24 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 13 3 200 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0874
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 4 3 132 2 22 10 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_0205_0332 :
    rowColumnCheck integerGrams directData pair0205 332 = true :=
  row_decoded_column integerGrams directData pair0205 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0332 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0205 pair0332 3 10 5 12 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0205.permutations
    pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData pair0205 pair0332 205 332 76 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0205
    pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 12 10 140 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0206 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    12 5 10 192 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0213 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 12 3 192 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0675
    ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 5 3 140 2 21 18 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0682 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0205_0396 :
    rowColumnCheck integerGrams directData pair0205 396 = true :=
  row_decoded_column integerGrams directData pair0205 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0396 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair0396 3 10 6 15 0 0 0 0 0 pair_query0205.permutations pair_query0396.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair0396 205 396 76 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0396 holo_map076 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    15 10 12 2 9 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 15 6 10 64 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 15 3 64 1 22 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 6 3 12 2 22 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_0455 :
    rowColumnCheck integerGrams directData pair0205 455 = true :=
  row_decoded_column integerGrams directData pair0205 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0455 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair0455 3 10 7 14 0 0 0 0 0 pair_query0205.permutations pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair0455 205 455 76 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    14 10 4 1 3 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 14 7 10 72 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 14 3 72 2 22 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 7 3 4 1 22 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_1007 :
    rowColumnCheck integerGrams directData pair0205 1007 = true :=
  row_decoded_column integerGrams directData pair0205 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair1007 3 10 17 21 0 0 0 0 0 pair_query0205.permutations pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair1007 205 1007 76 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17
    21 10 138 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 21 17 10 198 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 21 3 198 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0687 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 17 3 138 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query1142 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_1336 :
    rowColumnCheck integerGrams directData pair0205 1336 = true :=
  row_decoded_column integerGrams directData pair0205 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1336 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair1336 3 10 24 28 0 0 0 0 0 pair_query0205.permutations pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair1336 205 1336 76 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24
    28 10 170 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 24 10 230 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 28 3 230 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0694 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 24 3 170 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query1611 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_1616 :
    rowColumnCheck integerGrams directData pair0205 1616 = true :=
  row_decoded_column integerGrams directData pair0205 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1616 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair1616 3 10 31 35 0 0 0 0 0 pair_query0205.permutations pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair1616 205 1616 76 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31
    35 10 168 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 31 10 228 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 35 3 228 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0701 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 31 3 168 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_1847 :
    rowColumnCheck integerGrams directData pair0205 1847 = true :=
  row_decoded_column integerGrams directData pair0205 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1847 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair1847 3 10 38 42 0 0 0 0 0 pair_query0205.permutations pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair1847 205 1847 76 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38
    42 10 137 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 42 38 10 197 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 42 3 197 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0708 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 38 3 137 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query2549 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_2092 :
    rowColumnCheck integerGrams directData pair0205 2092 = true :=
  row_decoded_column integerGrams directData pair0205 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair2092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair2092 3 10 48 52 0 0 0 0 0 pair_query0205.permutations pair_query2092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair2092 205 2092 76 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query2092 holo_map076 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    52 10 153 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 48 10 213 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 52 3 213 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0718 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 48 3 153 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query3219 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_2237 :
    rowColumnCheck integerGrams directData pair0205 2237 = true :=
  row_decoded_column integerGrams directData pair0205 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair2237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair2237 3 10 58 62 0 0 0 0 0 pair_query0205.permutations pair_query2237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair2237 205 2237 76 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query2237 holo_map076 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58
    62 10 152 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 58 10 212 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 62 3 212 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0728 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 58 3 152 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_0008 :
    rowColumnCheck integerGrams directData pair0206 8 = true :=
  row_decoded_column integerGrams directData pair0206 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0008 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0206 pair0008 3 11 0 8 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0206.permutations
    pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData pair0206 pair0008 206 8 68 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0206
    pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 8 11 128 1 10 2 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    8 0 11 196 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0209 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 8 3 196 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0737
    ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 0 3 128 1 12 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0745 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0480
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0206_0075 :
    rowColumnCheck integerGrams directData pair0206 75 = true :=
  row_decoded_column integerGrams directData pair0206 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0075 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0206 pair0075 3 11 1 9 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0206.permutations
    pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData pair0206 pair0075 206 75 68 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0206
    pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 9 11 136 1 30 22 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 9 1 11 204 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0210 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 9 3 204 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0738 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 9 1 3 136 1 32 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0746 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1300 (by decide +kernel) )) scalar057_01)

theorem coefficient_0206_0141 :
    rowColumnCheck integerGrams directData pair0206 141 = true :=
  row_decoded_column integerGrams directData pair0206 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0141 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0206 pair0141 3 11 2 10 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0206.permutations
    pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData pair0206 pair0141 206 141 68 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0206
    pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 10 11 8 1 30 22 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 2 11 76 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0211 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 10 3 76 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0739
    ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 2 3 8 1 32 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0747 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1300
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0206_0206 :
    rowColumnCheck integerGrams directData pair0206 206 = true :=
  row_decoded_column integerGrams directData pair0206 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0206 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0206 pair0206 3 11 3 11 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0206.permutations
    pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData pair0206 pair0206 206 206 68 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0206
    pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 11 11 0 0 3 11 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0212 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 11 3 11 68 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 11 3 68 1 13 13 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0740 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    11 3 3 0 0 11 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0748 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0740 (by decide +kernel) )) scalar057_06)

theorem coefficient_0206_0270 :
    rowColumnCheck integerGrams directData pair0206 270 = true :=
  row_decoded_column integerGrams directData pair0206 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair0270 3 11 4 12 0 0 0 0 0 pair_query0206.permutations pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair0270 206 270 68 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4
    12 11 132 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0205 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 12 4 11 192 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 12 3 192 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 4 3 132 2 21 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0271 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_0333 :
    rowColumnCheck integerGrams directData pair0206 333 = true :=
  row_decoded_column integerGrams directData pair0206 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair0333 3 11 5 13 0 0 0 0 0 pair_query0206.permutations pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair0333 206 333 68 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    13 11 140 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 13 5 11 200 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 13 3 200 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0742 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 5 3 140 2 23 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0338
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_0395 :
    rowColumnCheck integerGrams directData pair0206 395 = true :=
  row_decoded_column integerGrams directData pair0206 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair0395 3 11 6 14 0 0 0 0 0 pair_query0206.permutations pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair0395 206 395 68 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    14 11 12 2 9 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 14 6 11 72 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 14 3 72 2 23 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 6 3 12 2 23 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_0456 :
    rowColumnCheck integerGrams directData pair0206 456 = true :=
  row_decoded_column integerGrams directData pair0206 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair0456 3 11 7 15 0 0 0 0 0 pair_query0206.permutations pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair0456 206 456 68 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    15 11 4 1 3 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 15 7 11 64 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 15 3 64 1 23 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 7 3 4 1 23 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_0957 :
    rowColumnCheck integerGrams directData pair0206 957 = true :=
  row_decoded_column integerGrams directData pair0206 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0957 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206
    pair0957 3 11 16 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0206.permutations pair_query0957.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0206 pair0957 206 957 68 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0957 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 21 11 130 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 21 16 11 198 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 16 21 3 198 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0753 ordered_query1410 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 16 3 130 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0758 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0206_1152 :
    rowColumnCheck integerGrams directData pair0206 1152 = true :=
  row_decoded_column integerGrams directData pair0206 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair1152 3 11 20 22 0 0 0 0 0 pair_query0206.permutations pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair1152 206 1152 68 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 22 11 134 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 22 20 11 194 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 20 22 3 194 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0757 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 20 3 134 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0759 ordered_query1343 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_1293 :
    rowColumnCheck integerGrams directData pair0206 1293 = true :=
  row_decoded_column integerGrams directData pair0206 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1293 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206
    pair1293 3 11 23 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0206.permutations pair_query1293.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0206 pair1293 206 1293 68 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1293 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 28 11 162 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 28 23 11 230 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 23 28 3 230 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0760 ordered_query1879 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 23 3 162 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0765 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0206_1460 :
    rowColumnCheck integerGrams directData pair0206 1460 = true :=
  row_decoded_column integerGrams directData pair0206 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair1460 3 11 27 29 0 0 0 0 0 pair_query0206.permutations pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair1460 206 1460 68 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    27 29 11 166 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 27 11 226 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 27 29 3 226 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0764 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 27 3 166 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0766 ordered_query1812 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_1580 :
    rowColumnCheck integerGrams directData pair0206 1580 = true :=
  row_decoded_column integerGrams directData pair0206 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1580 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206
    pair1580 3 11 30 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0206.permutations pair_query1580.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0206 pair1580 206 1580 68 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1580 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 35 11 160 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 35
    30 11 228 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0236 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 30 35 3 228 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0767
    ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 30 3 160 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0772 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0206_1719 :
    rowColumnCheck integerGrams directData pair0206 1719 = true :=
  row_decoded_column integerGrams directData pair0206 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair1719 3 11 34 36 0 0 0 0 0 pair_query0206.permutations pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair1719 206 1719 68 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    34 36 11 164 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 34 11 224 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 34 36 3 224 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0771 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 36 34 3 164 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0773 ordered_query2281 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_1818 :
    rowColumnCheck integerGrams directData pair0206 1818 = true :=
  row_decoded_column integerGrams directData pair0206 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1818 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206
    pair1818 3 11 37 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0206.permutations pair_query1818.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0206 pair1818 206 1818 68 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1818 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 42 11 129 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 42 37 11 197 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0243 ordered_query2490 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 37 42 3 197 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0774 ordered_query2817 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 37 3 129 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0779 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0206_1929 :
    rowColumnCheck integerGrams directData pair0206 1929 = true :=
  row_decoded_column integerGrams directData pair0206 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair1929 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair1929 3 11 41 43 0 0 0 0 0 pair_query0206.permutations pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair1929 206 1929 68 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 43 11 133 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 43 41 11 193 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query2758 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 41 43 3 193 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0778 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 43 41 3 133 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0780 ordered_query2750 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_2073 :
    rowColumnCheck integerGrams directData pair0206 2073 = true :=
  row_decoded_column integerGrams directData pair0206 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair2073 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206
    pair2073 3 11 47 52 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0206.permutations pair_query2073.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0206 pair2073 206 2073 68 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0206 pair_query2073 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 52 11 145 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 52 47 11 213 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0253 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 47 52 3 213 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0784 ordered_query3487 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 47 3 145 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0789 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0206_2144 :
    rowColumnCheck integerGrams directData pair0206 2144 = true :=
  row_decoded_column integerGrams directData pair0206 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair2144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair2144 3 11 51 53 0 0 0 0 0 pair_query0206.permutations pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair2144 206 2144 68 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    51 53 11 149 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 51 11 209 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 51 53 3 209 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0788 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 53 51 3 149 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0790 ordered_query3420 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0206_2228 :
    rowColumnCheck integerGrams directData pair0206 2228 = true :=
  row_decoded_column integerGrams directData pair0206 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair2228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206
    pair2228 3 11 57 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0206.permutations pair_query2228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0206 pair2228 206 2228 68 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0206 pair_query2228 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 62 11 144 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0258 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 62
    57 11 212 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0263 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 57 62 3 212 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0794
    ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 57 3 144 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0799 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0206_2259 :
    rowColumnCheck integerGrams directData pair0206 2259 = true :=
  row_decoded_column integerGrams directData pair0206 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair2259 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0206 pair2259 3 11 61 63 0 0 0 0 0 pair_query0206.permutations pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0206 pair2259 206 2259 68 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0206 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    61 63 11 148 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 61 11 208 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query4098 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 61 63 3 208 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0798 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 63 61 3 148 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0800 ordered_query4090 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0207_0015 :
    rowColumnCheck integerGrams directData pair0207 15 = true :=
  row_decoded_column integerGrams directData pair0207 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0015 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0207 pair0015 3 12 0 15 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0207.permutations
    pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair0015 207 15 192 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 15 12 128 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    15 0 12 64 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0216 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 15 3 64 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0804
    ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 0 3 128 1 3 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0819 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0120
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0207_0080 :
    rowColumnCheck integerGrams directData pair0207 80 = true :=
  row_decoded_column integerGrams directData pair0207 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0207 pair0080 3 12 1 14 0 0 0 0 0 pair_query0207.permutations pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0207 pair0080 207 80 192 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0207 pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    14 12 136 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 14 1 12 72 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 14 3 72 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 1 3 136 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) )) scalar065_10)

theorem coefficient_0207_0144 :
    rowColumnCheck integerGrams directData pair0207 144 = true :=
  row_decoded_column integerGrams directData pair0207 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0207 pair0144 3 12 2 13 0 0 0 0 0 pair_query0207.permutations pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0207 pair0144 207 144 192 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0207 pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    13 12 8 1 30 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 13 2 12 200 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 13 3 200 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 2 3 8 1 3 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) )) scalar065_10)

theorem coefficient_0207_0207 :
    rowColumnCheck integerGrams directData pair0207 207 = true :=
  row_decoded_column integerGrams directData pair0207 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0207 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0207
    pair0207 3 12 3 12 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0207.permutations pair_query0207.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0207 pair0207 207 207 192 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0207 pair_query0207 holo_map192 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 12 12 0 0 3 12 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 3 12 192 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 12 3 192 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0807
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 3 3 0 0 12 3 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0807 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0207_0269 :
    rowColumnCheck integerGrams directData pair0207 269 = true :=
  row_decoded_column integerGrams directData pair0207 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0207 pair0269 3 12 4 11 0 0 0 0 0 pair_query0207.permutations pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0207 pair0269 207 269 192 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0207 pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    4 11 12 132 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0205 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 11 4 12 68 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 11 3 68 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 4 3 132 2 24 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0271 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0207_0330 :
    rowColumnCheck integerGrams directData pair0207 330 = true :=
  row_decoded_column integerGrams directData pair0207 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0330 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0207 pair0330 3 12 5 10 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0207.permutations
    pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair0330 207 330 192 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 10 12 140 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0206 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 5 12 76 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0211 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 10 3 76 2 24 18 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0809
    ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 5 3 140 2 24 18 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0814 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690
    (by decide +kernel) )) scalar056_12)

theorem coefficient_0207_0390 :
    rowColumnCheck integerGrams directData pair0207 390 = true :=
  row_decoded_column integerGrams directData pair0207 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0390 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0207
    pair0390 3 12 6 9 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0207.permutations pair_query0390.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0207 pair0390 207 390 192 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0207 pair_query0390 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6 9 12 12 2 9 21 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0207 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 6 12 204 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 9 3 204 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0810 ordered_query0606
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 6 3 12 2 24 18 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )) scalar056_00)

theorem coefficient_0207_0449 :
    rowColumnCheck integerGrams directData pair0207 449 = true :=
  row_decoded_column integerGrams directData pair0207 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair0449 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0207 pair0449 3 12 7 8 0 0 0 0 0 pair_query0207.permutations pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0207 pair0449 207 449 192 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0207 pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    7 8 12 4 1 3 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 8 7 12 196 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 8 3 196 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 7 3 4 1 30 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) )) scalar065_10)

theorem coefficient_0207_1105 :
    rowColumnCheck integerGrams directData pair0207 1105 = true :=
  row_decoded_column integerGrams directData pair0207 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1105 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0207 pair1105 3 12 19 22 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0207.permutations
    pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair1105 207 1105 192 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 22 12 2 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0220 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 22 19 12 194 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0223 ordered_query1285 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 19 22 3 194 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0823 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 19 3 2 1 6 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0826 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0253 (by decide +kernel) )) scalar063_03)

theorem coefficient_0207_1420 :
    rowColumnCheck integerGrams directData pair0207 1420 = true :=
  row_decoded_column integerGrams directData pair0207 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1420 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0207 pair1420 3 12 26 29 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0207.permutations
    pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair1420 207 1420 192 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 29 12 34 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0227 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 29 26 12 226 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0230 ordered_query1754 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 26 29 3 226 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0830 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    29 26 3 34 1 6 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0833 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0253 (by decide +kernel) )) scalar063_03)

theorem coefficient_0207_1686 :
    rowColumnCheck integerGrams directData pair0207 1686 = true :=
  row_decoded_column integerGrams directData pair0207 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1686 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0207 pair1686 3 12 33 36 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0207.permutations
    pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair1686 207 1686 192 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 36 12 32 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0234 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 36 33 12 224 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0237 ordered_query2223 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 33 36 3 224 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0837 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    36 33 3 32 1 6 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0840 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0253 (by decide +kernel) )) scalar063_03)

theorem coefficient_0207_1903 :
    rowColumnCheck integerGrams directData pair0207 1903 = true :=
  row_decoded_column integerGrams directData pair0207 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1903 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0207 pair1903 3 12 40 43 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0207.permutations
    pair_query1903.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair1903 207 1903 192 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query1903 holo_map192 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 43 12 1 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0241 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 43 40 12 193 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0244 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 40 43 3 193 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0844 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 40 3 1 1 6 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0847 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0253 (by decide +kernel) )) scalar063_03)

theorem coefficient_0207_2128 :
    rowColumnCheck integerGrams directData pair0207 2128 = true :=
  row_decoded_column integerGrams directData pair0207 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair2128 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0207 pair2128 3 12 50 53 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0207.permutations
    pair_query2128.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair2128 207 2128 192 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query2128 holo_map192 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 53 12 17 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0251 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 53 50 12 209 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0254 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 50 53 3 209 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0854 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    53 50 3 17 1 6 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0857 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0253 (by decide +kernel) )) scalar063_03)

theorem coefficient_0207_2253 :
    rowColumnCheck integerGrams directData pair0207 2253 = true :=
  row_decoded_column integerGrams directData pair0207 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair2253 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0207 pair2253 3 12 60 63 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0207.permutations
    pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData pair0207 pair2253 207 2253 192 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0207
    pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 63 12 16 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0261 ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 63 60 12 208 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0264 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 60 63 3 208 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0864 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    63 60 3 16 1 6 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0867 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0253 (by decide +kernel) )) scalar063_03)

theorem coefficient_0208_0014 :
    rowColumnCheck integerGrams directData pair0208 14 = true :=
  row_decoded_column integerGrams directData pair0208 pair0014 14 pair_query0014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0014 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair0014 3 13 0 14 0 0 0 0 0 pair_query0208.permutations pair_query0014.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair0014 208 14 200 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0014 holo_map200 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    14 13 128 1 10 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 14 0 13 72 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 14 3 72 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0871 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 0 3 128 1 33 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_0081 :
    rowColumnCheck integerGrams directData pair0208 81 = true :=
  row_decoded_column integerGrams directData pair0208 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0081 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0208 pair0081 3 13 1 15 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0208.permutations
    pair_query0081.permutations (row_hnum_of_cached_queries integerGrams directData pair0208 pair0081 208 81 200 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0208 pair_query0081 holo_map200 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 15 13 136 1 30 33 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 15 1 13 64 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 15 3 64 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0872 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 15 1 3 136 1 23 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0886 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940 (by decide +kernel) )) scalar030_02)

theorem coefficient_0208_0143 :
    rowColumnCheck integerGrams directData pair0208 143 = true :=
  row_decoded_column integerGrams directData pair0208 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair0143 3 13 2 12 0 0 0 0 0 pair_query0208.permutations pair_query0143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair0143 208 143 200 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0143 holo_map200 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    12 13 8 1 30 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1203 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 12 2 13 192 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 12 3 192 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 2 3 8 1 13 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_0208 :
    rowColumnCheck integerGrams directData pair0208 208 = true :=
  row_decoded_column integerGrams directData pair0208 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0208 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0208 pair0208 3 13 3 13 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0208.permutations
    pair_query0208.permutations (row_hnum_of_cached_queries integerGrams directData pair0208 pair0208 208 208 200 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0208
    pair_query0208 holo_map200 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 13 13 0 0 3 13 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0214 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 13 3 13 200 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 13 3 200 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0874 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    13 3 3 0 0 13 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0884 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0874 (by decide +kernel) )) scalar047_03)

theorem coefficient_0208_0268 :
    rowColumnCheck integerGrams directData pair0208 268 = true :=
  row_decoded_column integerGrams directData pair0208 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0268 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208
    pair0268 3 13 4 10 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0208.permutations pair_query0268.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0208 pair0268 208 268 200 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0268
    holo_map200 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 10 13 132 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0205 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 4 13 76 2 9 20 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 10 3 76 2 25 18 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0875
    ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 4 3 132 2 27 10 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0208_0331 :
    rowColumnCheck integerGrams directData pair0208 331 = true :=
  row_decoded_column integerGrams directData pair0208 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0331 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair0331 3 13 5 11 0 0 0 0 0 pair_query0208.permutations pair_query0331.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair0331 208 331 200 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0331 holo_map200 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    5 11 13 140 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 11 5 13 68 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 11 3 68 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 5 3 140 2 26 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0338
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_0389 :
    rowColumnCheck integerGrams directData pair0208 389 = true :=
  row_decoded_column integerGrams directData pair0208 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0389 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0208 pair0389 3 13 6 8 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0208.permutations
    pair_query0389.permutations (row_hnum_of_cached_queries integerGrams directData pair0208 pair0389 208 389 200 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0208
    pair_query0389 holo_map200 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6 8 13 12 2 9 20 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0207 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    8 6 13 196 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0209 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 8 3 196 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0877
    ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 6 3 12 2 25 18 28 1 1
    (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0879 ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0208_0450 :
    rowColumnCheck integerGrams directData pair0208 450 = true :=
  row_decoded_column integerGrams directData pair0208 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0450 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair0450 3 13 7 9 0 0 0 0 0 pair_query0208.permutations pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair0450 208 450 200 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    7 9 13 4 1 3 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 9 7 13 204 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 9 3 204 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 7 3 4 1 31 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_1057 :
    rowColumnCheck integerGrams directData pair0208 1057 = true :=
  row_decoded_column integerGrams directData pair0208 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair1057 3 13 18 22 0 0 0 0 0 pair_query0208.permutations pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair1057 208 1057 200 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 22 13 10 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 22 18 13 194 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 22 3 194 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0889 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 18 3 10 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_1379 :
    rowColumnCheck integerGrams directData pair0208 1379 = true :=
  row_decoded_column integerGrams directData pair0208 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair1379 3 13 25 29 0 0 0 0 0 pair_query0208.permutations pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair1379 208 1379 200 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 29 13 42 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 25 13 226 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 29 3 226 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0896 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 25 3 42 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_1652 :
    rowColumnCheck integerGrams directData pair0208 1652 = true :=
  row_decoded_column integerGrams directData pair0208 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1652 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair1652 3 13 32 36 0 0 0 0 0 pair_query0208.permutations pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair1652 208 1652 200 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 36 13 40 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 32 13 224 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32 36 3 224 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0903 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 32 3 40 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_1876 :
    rowColumnCheck integerGrams directData pair0208 1876 = true :=
  row_decoded_column integerGrams directData pair0208 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair1876 3 13 39 43 0 0 0 0 0 pair_query0208.permutations pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair1876 208 1876 200 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 43 13 9 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 43 39 13 193 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 43 3 193 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0910 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 39 3 9 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query2616 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_2111 :
    rowColumnCheck integerGrams directData pair0208 2111 = true :=
  row_decoded_column integerGrams directData pair0208 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair2111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair2111 3 13 49 53 0 0 0 0 0 pair_query0208.permutations pair_query2111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair2111 208 2111 200 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query2111 holo_map200 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 53 13 25 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 49 13 209 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 49 53 3 209 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0920 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 49 3 25 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query3286 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0208_2246 :
    rowColumnCheck integerGrams directData pair0208 2246 = true :=
  row_decoded_column integerGrams directData pair0208 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair2246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0208 pair2246 3 13 59 63 0 0 0 0 0 pair_query0208.permutations pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0208 pair2246 208 2246 200 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0208 pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 63 13 24 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 59 13 208 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 59 63 3 208 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0930 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 59 3 24 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0934 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_0013 :
    rowColumnCheck integerGrams directData pair0209 13 = true :=
  row_decoded_column integerGrams directData pair0209 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair0013 3 14 0 13 0 0 0 0 0 pair_query0209.permutations pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair0013 209 13 72 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 13
    14 128 1 10 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 13 0 14 200 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 13 3 200 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 0 3 128 1 23 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_0078 :
    rowColumnCheck integerGrams directData pair0209 78 = true :=
  row_decoded_column integerGrams directData pair0209 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair0078 3 14 1 12 0 0 0 0 0 pair_query0209.permutations pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair0078 209 78 72 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 12
    14 136 1 30 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 12 1 14 192 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 12 3 192 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 1 3 136 1 13 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_0146 :
    rowColumnCheck integerGrams directData pair0209 146 = true :=
  row_decoded_column integerGrams directData pair0209 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0146 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0209 pair0146 3 14 2 15 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0209.permutations
    pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData pair0209 pair0146 209 146 72 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0209
    pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 15 14 8 1 30 33 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    15 2 14 64 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 15 3 64 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0940
    ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 2 3 8 1 23 20 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0953 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940
    (by decide +kernel) )) scalar030_02)

theorem coefficient_0209_0209 :
    rowColumnCheck integerGrams directData pair0209 209 = true :=
  row_decoded_column integerGrams directData pair0209 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0209 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0209 pair0209 3 14 3 14 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0209.permutations
    pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData pair0209 pair0209 209 209 72 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0209
    pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 14 14 0 0 3 14 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0215 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 14 3 14 72 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 14 3 72 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0941 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    14 3 3 0 0 14 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0952 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0941 (by decide +kernel) )) scalar047_03)

theorem coefficient_0209_0267 :
    rowColumnCheck integerGrams directData pair0209 267 = true :=
  row_decoded_column integerGrams directData pair0209 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0267 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0209 pair0267 3 14 4 9 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0209.permutations
    pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData pair0209 pair0267 209 267 72 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0209
    pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 9 14 132 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0205 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    9 4 14 204 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0210 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 9 3 204 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0942 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    9 4 3 132 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0947 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0738 (by decide +kernel) )) scalar047_00)

theorem coefficient_0209_0328 :
    rowColumnCheck integerGrams directData pair0209 328 = true :=
  row_decoded_column integerGrams directData pair0209 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0328 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209
    pair0328 3 14 5 8 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0209.permutations pair_query0328.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0209 pair0328 209 328 72 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0209 pair_query0328 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 8 14 140 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0206 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 5 14 196 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 8 3 196 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0539 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 5 3 140 2 25 18 28 1 (-1) (-34242231940427512342629963675)
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )) scalar030_01)

theorem coefficient_0209_0392 :
    rowColumnCheck integerGrams directData pair0209 392 = true :=
  row_decoded_column integerGrams directData pair0209 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0392 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair0392 3 14 6 11 0 0 0 0 0 pair_query0209.permutations pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair0392 209 392 72 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    11 14 12 2 9 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 11 6 14 68 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0142
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 11 3 68 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 6 3 12 2 26 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_0451 :
    rowColumnCheck integerGrams directData pair0209 451 = true :=
  row_decoded_column integerGrams directData pair0209 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair0451 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair0451 3 14 7 10 0 0 0 0 0 pair_query0209.permutations pair_query0451.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair0451 209 451 72 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query0451 holo_map072 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    10 14 4 1 3 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 10 7 14 76 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 10 3 76 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 7 3 4 1 32 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_1008 :
    rowColumnCheck integerGrams directData pair0209 1008 = true :=
  row_decoded_column integerGrams directData pair0209 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair1008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair1008 3 14 17 22 0 0 0 0 0 pair_query0209.permutations pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair1008 209 1008 72 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17
    22 14 138 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 22 17 14 194 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 22 3 194 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0955 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 17 3 138 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0960 ordered_query1142 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_1337 :
    rowColumnCheck integerGrams directData pair0209 1337 = true :=
  row_decoded_column integerGrams directData pair0209 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair1337 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair1337 3 14 24 29 0 0 0 0 0 pair_query0209.permutations pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair1337 209 1337 72 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24
    29 14 170 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 24 14 226 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24 29 3 226 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 24 3 170 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0967 ordered_query1611 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_1617 :
    rowColumnCheck integerGrams directData pair0209 1617 = true :=
  row_decoded_column integerGrams directData pair0209 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair1617 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair1617 3 14 31 36 0 0 0 0 0 pair_query0209.permutations pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair1617 209 1617 72 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31
    36 14 168 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 31 14 224 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31 36 3 224 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0969 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 31 3 168 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0974 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
