/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch002.coefficient_0268_0014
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0268_0014 :
    rowColumnCheck integerGrams directData pair0268 14 = true :=
  row_decoded_column integerGrams directData pair0268 pair0014 14 pair_query0014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0014 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair0014 4 10 0 14 0 0 0 0 0 pair_query0268.permutations pair_query0014.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair0014 268 14 200 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query0014 holo_map200 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    14 10 4 1 10 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0432 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 14 0 10 204 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 14 4 204 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0670 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 0 4 4 1 22 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0004 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0880 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_0081 :
    rowColumnCheck integerGrams directData pair0268 81 = true :=
  row_decoded_column integerGrams directData pair0268 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0081 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0268 pair0081 4 10 1 15 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0268.permutations
    pair_query0081.permutations (row_hnum_of_cached_queries integerGrams directData pair0268 pair0081 268 81 200 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0268
    pair_query0081 holo_map200 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 15 10 12 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0269 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    15 1 10 196 2 20 9 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0283 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 15 4 196 2 18 25 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0671 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    15 1 4 12 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0685 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) )) scalar047_00)

theorem coefficient_0268_0143 :
    rowColumnCheck integerGrams directData pair0268 143 = true :=
  row_decoded_column integerGrams directData pair0268 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair0143 4 10 2 12 0 0 0 0 0 pair_query0268.permutations pair_query0143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair0143 268 143 200 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query0143 holo_map200 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    2 12 10 140 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 12 2 10 68 1 20 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0802 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 12 4 68 1 12 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 2 4 140 2 21 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0138 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_0208 :
    rowColumnCheck integerGrams directData pair0268 208 = true :=
  row_decoded_column integerGrams directData pair0268 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0208 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268
    pair0208 4 10 3 13 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0268.permutations pair_query0208.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0268 pair0208 268 208 200 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0268 pair_query0208
    holo_map200 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 13 10 132 2 10 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0271 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    13 3 10 76 2 20 9 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 13 4 76 2 18 25 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0673
    ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 3 4 132 2 22 1 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0617
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0268_0268 :
    rowColumnCheck integerGrams directData pair0268 268 = true :=
  row_decoded_column integerGrams directData pair0268 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0268 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0268 pair0268 4 10 4 10 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0268.permutations
    pair_query0268.permutations (row_hnum_of_cached_queries integerGrams directData pair0268 pair0268 268 268 200 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0268
    pair_query0268 holo_map200 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 10 10 0 0 4 10 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0278 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 10 4 10 200 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 10 4 200 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0674 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    10 4 4 0 0 10 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0680 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0674 (by decide +kernel) )) scalar047_03)

theorem coefficient_0268_0331 :
    rowColumnCheck integerGrams directData pair0268 331 = true :=
  row_decoded_column integerGrams directData pair0268 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0331 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair0331 4 10 5 11 0 0 0 0 0 pair_query0268.permutations pair_query0331.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair0331 268 331 200 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query0331 holo_map200 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    5 11 10 8 1 1 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 11 5 10 192 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 11 4 192 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 5 4 8 1 22 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_0389 :
    rowColumnCheck integerGrams directData pair0268 389 = true :=
  row_decoded_column integerGrams directData pair0268 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0389 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0268 pair0389 4 10 6 8 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0268.permutations
    pair_query0389.permutations (row_hnum_of_cached_queries integerGrams directData pair0268 pair0389 268 389 200 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0268 pair_query0389 holo_map200 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 8 10 136 1 1 2 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 8 6 10 64 1 30 32 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 8 4 64 1 22 20 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0676 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0900 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 8 6 4 136 1 12 11 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0678 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0491 (by decide +kernel) )) scalar047_02)

theorem coefficient_0268_0450 :
    rowColumnCheck integerGrams directData pair0268 450 = true :=
  row_decoded_column integerGrams directData pair0268 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair0450 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair0450 4 10 7 9 0 0 0 0 0 pair_query0268.permutations pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair0450 268 450 200 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    7 9 10 128 1 1 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 9 7 10 72 2 24 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 9 4 72 2 22 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 7 4 128 1 22 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_1057 :
    rowColumnCheck integerGrams directData pair0268 1057 = true :=
  row_decoded_column integerGrams directData pair0268 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair1057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair1057 4 10 18 22 0 0 0 0 0 pair_query0268.permutations pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair1057 268 1057 200 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 22 10 142 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 18 10 70 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 22 4 70 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 18 4 142 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0692 ordered_query1210 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_1379 :
    rowColumnCheck integerGrams directData pair0268 1379 = true :=
  row_decoded_column integerGrams directData pair0268 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair1379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair1379 4 10 25 29 0 0 0 0 0 pair_query0268.permutations pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair1379 268 1379 200 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    25 29 10 174 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 25 10 102 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 29 4 102 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 25 4 174 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0699 ordered_query1679 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_1652 :
    rowColumnCheck integerGrams directData pair0268 1652 = true :=
  row_decoded_column integerGrams directData pair0268 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair1652 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair1652 4 10 32 36 0 0 0 0 0 pair_query0268.permutations pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair1652 268 1652 200 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    32 36 10 172 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 32 10 100 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 36 4 100 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 32 4 172 3 5 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0706 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_1876 :
    rowColumnCheck integerGrams directData pair0268 1876 = true :=
  row_decoded_column integerGrams directData pair0268 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair1876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair1876 4 10 39 43 0 0 0 0 0 pair_query0268.permutations pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair1876 268 1876 200 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 43 10 141 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 39 10 69 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 43 4 69 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 39 4 141 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0713 ordered_query2617 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_2111 :
    rowColumnCheck integerGrams directData pair0268 2111 = true :=
  row_decoded_column integerGrams directData pair0268 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair2111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair2111 4 10 49 53 0 0 0 0 0 pair_query0268.permutations pair_query2111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair2111 268 2111 200 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query2111 holo_map200 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    49 53 10 157 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 49 10 85 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 53 4 85 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 49 4 157 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0723 ordered_query3287 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0268_2246 :
    rowColumnCheck integerGrams directData pair0268 2246 = true :=
  row_decoded_column integerGrams directData pair0268 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0268 pair2246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0268 pair2246 4 10 59 63 0 0 0 0 0 pair_query0268.permutations pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0268 pair2246 268 2246 200 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0268 pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    59 63 10 156 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 59 10 84 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 63 4 84 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 59 4 156 3 5 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0733 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_0015 :
    rowColumnCheck integerGrams directData pair0269 15 = true :=
  row_decoded_column integerGrams directData pair0269 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair0015 4 11 0 15 0 0 0 0 0 pair_query0269.permutations pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair0015 269 15 192 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    15 11 4 1 10 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 15 0 11 196 2 20 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 15 4 196 2 17 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0737 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 0 4 4 1 23 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0004 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_0080 :
    rowColumnCheck integerGrams directData pair0269 80 = true :=
  row_decoded_column integerGrams directData pair0269 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0080 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269
    pair0080 4 11 1 14 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0269.permutations pair_query0080.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0269 pair0080 269 80 192 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0269 pair_query0080
    holo_map192 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 14 11 12 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 1 11 204 2 20 8 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 14 4 204 2 19 25 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0738 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 1 4 12 2 23 1 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645 (by decide +kernel) )) scalar047_01)

theorem coefficient_0269_0144 :
    rowColumnCheck integerGrams directData pair0269 144 = true :=
  row_decoded_column integerGrams directData pair0269 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0144 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0269 pair0144 4 11 2 13 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0269.permutations
    pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData pair0269 pair0144 269 144 192 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0269
    pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 13 11 140 2 10 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0270 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    13 2 11 76 2 20 8 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0281 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 13 4 76 2 19 25 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0739
    ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 2 4 140 2 23 1 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0750 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0269_0207 :
    rowColumnCheck integerGrams directData pair0269 207 = true :=
  row_decoded_column integerGrams directData pair0269 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0207 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair0207 4 11 3 12 0 0 0 0 0 pair_query0269.permutations pair_query0207.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair0207 269 207 192 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query0207 holo_map192 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    3 12 11 132 2 10 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0271 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 12 3 11 68 1 20 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0803 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 12 4 68 1 13 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 3 4 132 2 21 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0205 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_0269 :
    rowColumnCheck integerGrams directData pair0269 269 = true :=
  row_decoded_column integerGrams directData pair0269 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0269 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0269 pair0269 4 11 4 11 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0269.permutations
    pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData pair0269 pair0269 269 269 192 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0269
    pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 11 11 0 0 4 11 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0279 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 11 4 11 192 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 11 4 192 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0741 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    11 4 4 0 0 11 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0748 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0741 (by decide +kernel) )) scalar047_03)

theorem coefficient_0269_0330 :
    rowColumnCheck integerGrams directData pair0269 330 = true :=
  row_decoded_column integerGrams directData pair0269 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0330 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair0330 4 11 5 10 0 0 0 0 0 pair_query0269.permutations pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair0330 269 330 192 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    5 10 11 8 1 1 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0062 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 10 5 11 200 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 10 4 200 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0742 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 5 4 8 1 32 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_0390 :
    rowColumnCheck integerGrams directData pair0269 390 = true :=
  row_decoded_column integerGrams directData pair0269 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0390 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair0390 4 11 6 9 0 0 0 0 0 pair_query0269.permutations pair_query0390.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair0390 269 390 192 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query0390 holo_map192 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    6 9 11 136 1 1 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0062 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 9 6 11 72 2 24 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 9 4 72 2 23 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 6 4 136 1 32 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_0449 :
    rowColumnCheck integerGrams directData pair0269 449 = true :=
  row_decoded_column integerGrams directData pair0269 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair0449 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0269 pair0449 4 11 7 8 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0269.permutations
    pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData pair0269 pair0449 269 449 192 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0269 pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 8 11 128 1 1 2 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 8 7 11 64 1 30 33 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 8 4 64 1 23 20 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0744 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 8 7 4 128 1 12 11 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0491 (by decide +kernel) )) scalar047_02)

theorem coefficient_0269_1105 :
    rowColumnCheck integerGrams directData pair0269 1105 = true :=
  row_decoded_column integerGrams directData pair0269 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair1105 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair1105 4 11 19 22 0 0 0 0 0 pair_query0269.permutations pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair1105 269 1105 192 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 22 11 134 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 19 11 70 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 22 4 70 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0756 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 19 4 134 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0759 ordered_query1277 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_1420 :
    rowColumnCheck integerGrams directData pair0269 1420 = true :=
  row_decoded_column integerGrams directData pair0269 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair1420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair1420 4 11 26 29 0 0 0 0 0 pair_query0269.permutations pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair1420 269 1420 192 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    26 29 11 166 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 26 11 102 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 29 4 102 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0763 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 26 4 166 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0766 ordered_query1746 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_1686 :
    rowColumnCheck integerGrams directData pair0269 1686 = true :=
  row_decoded_column integerGrams directData pair0269 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair1686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair1686 4 11 33 36 0 0 0 0 0 pair_query0269.permutations pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair1686 269 1686 192 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    33 36 11 164 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 33 11 100 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 36 4 100 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0770 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 36 33 4 164 3 5 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0773 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_1903 :
    rowColumnCheck integerGrams directData pair0269 1903 = true :=
  row_decoded_column integerGrams directData pair0269 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair1903 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair1903 4 11 40 43 0 0 0 0 0 pair_query0269.permutations pair_query1903.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair1903 269 1903 192 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query1903 holo_map192 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 43 11 133 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 40 11 69 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 40 43 4 69 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0777 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 43 40 4 133 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0780 ordered_query2684 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_2128 :
    rowColumnCheck integerGrams directData pair0269 2128 = true :=
  row_decoded_column integerGrams directData pair0269 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair2128 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair2128 4 11 50 53 0 0 0 0 0 pair_query0269.permutations pair_query2128.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair2128 269 2128 192 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query2128 holo_map192 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    50 53 11 149 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 50 11 85 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 50 53 4 85 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0787 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 53 50 4 149 3 5 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0790 ordered_query3354 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0269_2253 :
    rowColumnCheck integerGrams directData pair0269 2253 = true :=
  row_decoded_column integerGrams directData pair0269 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0269 pair2253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0269 pair2253 4 11 60 63 0 0 0 0 0 pair_query0269.permutations pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0269 pair2253 269 2253 192 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0269 pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    60 63 11 148 3 1 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 60 11 84 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60 63 4 84 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0797 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 63 60 4 148 3 5 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0800 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_0008 :
    rowColumnCheck integerGrams directData pair0270 8 = true :=
  row_decoded_column integerGrams directData pair0270 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair0008 4 12 0 8 0 0 0 0 0 pair_query0270.permutations pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair0008 270 8 68 1 10 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 8
    12 4 1 10 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0420 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 8 0 12 64 1 30 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1200 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 0 8 4 64 1 10 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0420 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 0 4 4 1 30 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1200 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_0075 :
    rowColumnCheck integerGrams directData pair0270 75 = true :=
  row_decoded_column integerGrams directData pair0270 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair0075 4 12 1 9 0 0 0 0 0 pair_query0270.permutations pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair0075 270 75 68 1 10 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1
    9 12 12 2 10 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 9 1 12 72 2 24 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 12 1 9 4 72 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 1 4 12 2 24 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_0141 :
    rowColumnCheck integerGrams directData pair0270 141 = true :=
  row_decoded_column integerGrams directData pair0270 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0141 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair0141 4 12 2 10 0 0 0 0 0 pair_query0270.permutations pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair0141 270 141 68 1 10 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2
    10 12 140 2 10 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 10 2 12 200 2 24 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0673 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 10 4 200 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 2 4 140 2 24 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query0138 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_0206 :
    rowColumnCheck integerGrams directData pair0270 206 = true :=
  row_decoded_column integerGrams directData pair0270 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair0206 4 12 3 11 0 0 0 0 0 pair_query0270.permutations pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair0206 270 206 68 1 10 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3
    11 12 132 2 10 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0271 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 11 3 12 192 2 24 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0673 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 11 4 192 2 10 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 3 4 132 2 24 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0205 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_0270 :
    rowColumnCheck integerGrams directData pair0270 270 = true :=
  row_decoded_column integerGrams directData pair0270 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0270 23865452385123749400000000000 16 4 (34602567905933968974342489180 +
    (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270
    pair0270 4 12 4 12 34602567905933968974342489180 38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080 pair_query0270.permutations pair_query0270.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0270 pair0270 270 270 68 1 10 10 20 (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query0270 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 12 12 0 0 4 12 67 1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
    ordered_query0272 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 4
    12 68 1 20 20 40 (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0820 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 12 4 68 1 30 30 40 (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1 ordered_query0808
    ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 4 4 0 0 12 4 67 1 1
    38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0 ordered_query0816 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0808 (by decide +kernel) )) scalar047_04)

theorem coefficient_0270_0333 :
    rowColumnCheck integerGrams directData pair0270 333 = true :=
  row_decoded_column integerGrams directData pair0270 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0333 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair0333 4 12 5 13 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair0333 270 333 68 1 10 11 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 13 12 8 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0273 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 13 5 12 76 2 20 21 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0281 ordered_query0347 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 13 4 76 2 24 25 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0809 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 13 5 4 8 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0817 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_0395 :
    rowColumnCheck integerGrams directData pair0270 395 = true :=
  row_decoded_column integerGrams directData pair0270 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0395 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair0395 4 12 6 14 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair0395 270 395 68 1 10 12 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 14 12 136 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0274 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 14 6 12 204 2 20 21 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0282 ordered_query0414 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 14 4 204 2 24 25 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0810 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 14 6 4 136 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0818 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_0456 :
    rowColumnCheck integerGrams directData pair0270 456 = true :=
  row_decoded_column integerGrams directData pair0270 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0456 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair0456 4 12 7 15 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair0456 270 456 68 1 10 13 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 15 12 128 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0275 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 7 12 196 2 20 21 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0283 ordered_query0481 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0581 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 15 4 196 2 24 25 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0811 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 15 7 4 128 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0819 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_0957 :
    rowColumnCheck integerGrams directData pair0270 957 = true :=
  row_decoded_column integerGrams directData pair0270 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair0957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair0957 4 12 16 21 0 0 0 0 0 pair_query0270.permutations pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair0957 270 957 68 1 10 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 21 12 6 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 16 12 66 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 21 4 66 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0820 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 21 16 4 6 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_1152 :
    rowColumnCheck integerGrams directData pair0270 1152 = true :=
  row_decoded_column integerGrams directData pair0270 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1152 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair1152 4 12 20 22 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair1152 270 1152 68 1 10 14 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 22 12 2 1 4 16 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0288 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0176 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 20 12 70 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0290 ordered_query1352 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 20 22 4 70 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0824 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 22 20 4 2 1 6 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0826 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0254 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_1293 :
    rowColumnCheck integerGrams directData pair0270 1293 = true :=
  row_decoded_column integerGrams directData pair0270 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair1293 4 12 23 28 0 0 0 0 0 pair_query0270.permutations pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair1293 270 1293 68 1 10 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    23 28 12 38 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 23 12 98 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 28 4 98 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0827 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 28 23 4 38 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query1545 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_1460 :
    rowColumnCheck integerGrams directData pair0270 1460 = true :=
  row_decoded_column integerGrams directData pair0270 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1460 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair1460 4 12 27 29 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair1460 270 1460 68 1 10 15 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 29 12 34 1 4 16 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0295 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0176 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 27 12 102 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0297 ordered_query1821 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27 29 4 102 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0831 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 29 27 4 34 1 6 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0833 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0254 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_1580 :
    rowColumnCheck integerGrams directData pair0270 1580 = true :=
  row_decoded_column integerGrams directData pair0270 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair1580 4 12 30 35 0 0 0 0 0 pair_query0270.permutations pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair1580 270 1580 68 1 10 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    30 35 12 36 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 30 12 96 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query2022 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 35 4 96 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0834 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 35 30 4 36 2 9 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query0839 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_1719 :
    rowColumnCheck integerGrams directData pair0270 1719 = true :=
  row_decoded_column integerGrams directData pair0270 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1719 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair1719 4 12 34 36 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair1719 270 1719 68 1 10 16 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 36 12 32 1 4 16 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0302 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0176 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 34 12 100 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0304 ordered_query2290
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34 36 4 100 2 9 19 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0838 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36 34 4 32 1 6 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0840
    ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0254 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_1818 :
    rowColumnCheck integerGrams directData pair0270 1818 = true :=
  row_decoded_column integerGrams directData pair0270 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair1818 4 12 37 42 0 0 0 0 0 pair_query0270.permutations pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair1818 270 1818 68 1 10 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 42 12 5 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 37 12 65 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 42 4 65 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 37 4 5 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_1929 :
    rowColumnCheck integerGrams directData pair0270 1929 = true :=
  row_decoded_column integerGrams directData pair0270 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair1929 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair1929 4 12 41 43 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair1929 270 1929 68 1 10 17 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 43 12 1 1 4 16 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0309 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0176 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 41 12 69 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0311 ordered_query2759 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 43 4 69 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0845 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 43 41 4 1 1 6 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0847 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0254 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_2073 :
    rowColumnCheck integerGrams directData pair0270 2073 = true :=
  row_decoded_column integerGrams directData pair0270 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair2073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair2073 4 12 47 52 0 0 0 0 0 pair_query0270.permutations pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair2073 270 2073 68 1 10 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    47 52 12 21 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 47 12 81 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 52 4 81 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 47 4 21 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query3153 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_2144 :
    rowColumnCheck integerGrams directData pair0270 2144 = true :=
  row_decoded_column integerGrams directData pair0270 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair2144 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair2144 4 12 51 53 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair2144 270 2144 68 1 10 18 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 53 12 17 1 4 16 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0319 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0176 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 51 12 85 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0321 ordered_query3429 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 53 4 85 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0855 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 53 51 4 17 1 6 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0857 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0254 (by decide +kernel) )) scalar065_11)

theorem coefficient_0270_2228 :
    rowColumnCheck integerGrams directData pair0270 2228 = true :=
  row_decoded_column integerGrams directData pair0270 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair2228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0270 pair2228 4 12 57 62 0 0 0 0 0 pair_query0270.permutations pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0270 pair2228 270 2228 68 1 10 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0270 pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    57 62 12 20 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 57 12 80 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 62 4 80 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0861 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 57 4 20 2 9 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query0866 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0270_2259 :
    rowColumnCheck integerGrams directData pair0270 2259 = true :=
  row_decoded_column integerGrams directData pair0270 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0270 pair2259 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0270 pair2259 4 12 61 63 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0270.permutations
    pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData pair0270 pair2259 270 2259 68 1 10 19 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0270 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 63 12 16 1 4 16 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0329 ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0176 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 61 12 84 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0331 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 63 4 84 2 9 19 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0865 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 63 61 4 16 1 6 14 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0867
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0254 (by decide +kernel) )) scalar065_11)

theorem coefficient_0271_0009 :
    rowColumnCheck integerGrams directData pair0271 9 = true :=
  row_decoded_column integerGrams directData pair0271 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair0009 4 13 0 9 0 0 0 0 0 pair_query0271.permutations pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair0009 271 9 76 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 9
    13 4 1 10 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0421 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 9 0 13 72 2 24 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 0 9 4 72 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0871 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 0 4 4 1 31 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_0074 :
    rowColumnCheck integerGrams directData pair0271 74 = true :=
  row_decoded_column integerGrams directData pair0271 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair0074 4 13 1 8 0 0 0 0 0 pair_query0271.permutations pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair0074 271 74 76 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1
    8 13 12 2 10 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 8 1 13 64 1 30 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1201 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 13 1 8 4 64 1 11 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 1 4 12 2 25 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_0142 :
    rowColumnCheck integerGrams directData pair0271 142 = true :=
  row_decoded_column integerGrams directData pair0271 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0142 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0271 pair0142 4 13 2 11 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0271.permutations
    pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData pair0271 pair0142 271 142 76 2 10 8 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0271
    pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 11 13 140 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0270 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    11 2 13 192 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0279 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 11 4 192 2 19 21 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0873 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    11 2 4 140 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0882 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0729 (by decide +kernel) )) scalar047_00)

theorem coefficient_0271_0205 :
    rowColumnCheck integerGrams directData pair0271 205 = true :=
  row_decoded_column integerGrams directData pair0271 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0205 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271
    pair0205 4 13 3 10 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0271.permutations pair_query0205.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0271 pair0205 271 205 76 2 10 9 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0271 pair_query0205 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 10 13 132 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 3 13 200 2 24 9 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 10 4 200 2 18 21 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0874 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 3 4 132 2 27 1 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_01)

theorem coefficient_0271_0271 :
    rowColumnCheck integerGrams directData pair0271 271 = true :=
  row_decoded_column integerGrams directData pair0271 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0271 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0271 pair0271 4 13 4 13 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0271.permutations
    pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData pair0271 pair0271 271 271 76 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0271
    pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 13 13 0 0 4 13 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0281 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 13 4 13 76 2 20 20 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 13 4 76 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0875 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    13 4 4 0 0 13 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0884 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0875 (by decide +kernel) )) scalar047_03)

theorem coefficient_0271_0332 :
    rowColumnCheck integerGrams directData pair0271 332 = true :=
  row_decoded_column integerGrams directData pair0271 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0332 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0271 pair0332 4 13 5 12 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0271.permutations
    pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData pair0271 pair0332 271 332 76 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0271 pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 12 13 8 1 1 3 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 12 5 13 68 1 20 21 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0821 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 12 4 68 1 31 30 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0876 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 12 5 4 8 1 13 11 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )) scalar047_02)

theorem coefficient_0271_0396 :
    rowColumnCheck integerGrams directData pair0271 396 = true :=
  row_decoded_column integerGrams directData pair0271 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0396 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair0396 4 13 6 15 0 0 0 0 0 pair_query0271.permutations pair_query0396.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair0396 271 396 76 2 10 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query0396 holo_map076 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 6 15 13 136 1 1 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 6 13 196 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 15 4 196 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 6 4 136 1 23 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_0455 :
    rowColumnCheck integerGrams directData pair0271 455 = true :=
  row_decoded_column integerGrams directData pair0271 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair0455 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair0455 4 13 7 14 0 0 0 0 0 pair_query0271.permutations pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair0455 271 455 76 2 10 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 7 14 13 128 1 1 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0063 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 14 7 13 204 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 14 4 204 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 7 4 128 1 33 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_1007 :
    rowColumnCheck integerGrams directData pair0271 1007 = true :=
  row_decoded_column integerGrams directData pair0271 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair1007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair1007 4 13 17 21 0 0 0 0 0 pair_query0271.permutations pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair1007 271 1007 76 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 21 13 14 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 17 13 66 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 21 4 66 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 17 4 14 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0892 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_1336 :
    rowColumnCheck integerGrams directData pair0271 1336 = true :=
  row_decoded_column integerGrams directData pair0271 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair1336 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair1336 4 13 24 28 0 0 0 0 0 pair_query0271.permutations pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair1336 271 1336 76 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    24 28 13 46 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 24 13 98 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 28 4 98 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 24 4 46 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0899 ordered_query1612 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_1616 :
    rowColumnCheck integerGrams directData pair0271 1616 = true :=
  row_decoded_column integerGrams directData pair0271 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair1616 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair1616 4 13 31 35 0 0 0 0 0 pair_query0271.permutations pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair1616 271 1616 76 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    31 35 13 44 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 31 13 96 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 35 4 96 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 31 4 44 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0906 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_1847 :
    rowColumnCheck integerGrams directData pair0271 1847 = true :=
  row_decoded_column integerGrams directData pair0271 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair1847 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair1847 4 13 38 42 0 0 0 0 0 pair_query0271.permutations pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair1847 271 1847 76 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 42 13 13 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 38 13 65 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 42 4 65 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0909 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 38 4 13 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0913 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_2092 :
    rowColumnCheck integerGrams directData pair0271 2092 = true :=
  row_decoded_column integerGrams directData pair0271 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair2092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair2092 4 13 48 52 0 0 0 0 0 pair_query0271.permutations pair_query2092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair2092 271 2092 76 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query2092 holo_map076 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    48 52 13 29 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 48 13 81 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 52 4 81 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 48 4 29 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0923 ordered_query3220 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0271_2237 :
    rowColumnCheck integerGrams directData pair0271 2237 = true :=
  row_decoded_column integerGrams directData pair0271 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0271 pair2237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0271 pair2237 4 13 58 62 0 0 0 0 0 pair_query0271.permutations pair_query2237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0271 pair2237 271 2237 76 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0271 pair_query2237 holo_map076 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    58 62 13 28 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 58 13 80 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 62 4 80 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0929 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 62 58 4 28 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0933 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_0010 :
    rowColumnCheck integerGrams directData pair0272 10 = true :=
  row_decoded_column integerGrams directData pair0272 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair0010 4 14 0 10 0 0 0 0 0 pair_query0272.permutations pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair0010 272 10 204 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    10 14 4 1 10 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 10 0 14 200 2 24 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 10 4 200 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 0 4 4 1 32 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0004 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_0077 :
    rowColumnCheck integerGrams directData pair0272 77 = true :=
  row_decoded_column integerGrams directData pair0272 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0077 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272
    pair0077 4 14 1 11 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0272.permutations pair_query0077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0272 pair0077 272 77 204 2 10 8 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0272 pair_query0077
    holo_map204 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 11 14 12 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 1 14 192 2 24 9 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 11 4 192 2 18 21 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 1 4 12 2 26 1 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) )) scalar047_01)

theorem coefficient_0272_0139 :
    rowColumnCheck integerGrams directData pair0272 139 = true :=
  row_decoded_column integerGrams directData pair0272 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair0139 4 14 2 8 0 0 0 0 0 pair_query0272.permutations pair_query0139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair0139 272 139 204 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query0139 holo_map204 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    2 8 14 140 2 10 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 8 2 14 64 1 30 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 8 4 64 1 12 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 2 4 140 2 25 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0138 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_0204 :
    rowColumnCheck integerGrams directData pair0272 204 = true :=
  row_decoded_column integerGrams directData pair0272 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0204 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0272 pair0204 4 14 3 9 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0272.permutations
    pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData pair0272 pair0204 272 204 204 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0272
    pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 9 14 132 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0271 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    9 3 14 72 2 24 9 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0277 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0681 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 9 4 72 2 18 21 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0941
    ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 3 4 132 2 26 1 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0947 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0272_0272 :
    rowColumnCheck integerGrams directData pair0272 272 = true :=
  row_decoded_column integerGrams directData pair0272 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0272 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0272 pair0272 4 14 4 14 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0272.permutations
    pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData pair0272 pair0272 272 272 204 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0272
    pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 14 14 0 0 4 14 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0282 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 14 4 14 204 2 20 20 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 14 4 204 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0942 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    14 4 4 0 0 14 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0952 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0942 (by decide +kernel) )) scalar047_03)

theorem coefficient_0272_0335 :
    rowColumnCheck integerGrams directData pair0272 335 = true :=
  row_decoded_column integerGrams directData pair0272 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair0335 4 14 5 15 0 0 0 0 0 pair_query0272.permutations pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair0335 272 335 204 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    5 15 14 8 1 1 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 5 14 196 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 15 4 196 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 5 4 8 1 23 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_0393 :
    rowColumnCheck integerGrams directData pair0272 393 = true :=
  row_decoded_column integerGrams directData pair0272 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0393 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0272 pair0393 4 14 6 12 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0272.permutations
    pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData pair0272 pair0393 272 393 204 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0272 pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 12 14 136 1 1 3 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 12 6 14 68 1 20 22 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0822 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 12 4 68 1 32 30 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0944 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1310 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 12 6 4 136 1 13 11 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )) scalar047_02)

theorem coefficient_0272_0454 :
    rowColumnCheck integerGrams directData pair0272 454 = true :=
  row_decoded_column integerGrams directData pair0272 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair0454 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair0454 4 14 7 13 0 0 0 0 0 pair_query0272.permutations pair_query0454.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair0454 272 454 204 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query0454 holo_map204 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    7 13 14 128 1 1 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 13 7 14 76 2 20 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 13 4 76 2 26 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 7 4 128 1 23 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query0951 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_1056 :
    rowColumnCheck integerGrams directData pair0272 1056 = true :=
  row_decoded_column integerGrams directData pair0272 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair1056 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair1056 4 14 18 21 0 0 0 0 0 pair_query0272.permutations pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair1056 272 1056 204 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 21 14 142 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 18 14 66 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 21 4 66 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0956 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 18 4 142 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0959 ordered_query1210 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_1378 :
    rowColumnCheck integerGrams directData pair0272 1378 = true :=
  row_decoded_column integerGrams directData pair0272 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair1378 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair1378 4 14 25 28 0 0 0 0 0 pair_query0272.permutations pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair1378 272 1378 204 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    25 28 14 174 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 25 14 98 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 28 4 98 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 25 4 174 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0966 ordered_query1679 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_1651 :
    rowColumnCheck integerGrams directData pair0272 1651 = true :=
  row_decoded_column integerGrams directData pair0272 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair1651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair1651 4 14 32 35 0 0 0 0 0 pair_query0272.permutations pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair1651 272 1651 204 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    32 35 14 172 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 32 14 96 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 35 4 96 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0970 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 32 4 172 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query0973 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
