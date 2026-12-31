/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch001.coefficient_0389_0081
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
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

theorem coefficient_0389_0081 :
    rowColumnCheck integerGrams directData pair0389 81 = true :=
  row_decoded_column integerGrams directData pair0389 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0081 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389
    pair0081 6 8 1 15 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query0389.permutations pair_query0081.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0389 pair0081 389 81 200 2 10 8 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0081
    holo_map200 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 15 8 132 2 18 25 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query0403 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    15 1 8 76 2 22 1 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 15 6 76 2 10 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0537
    ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15 1 6 132 2 20 9 28 1 (-1)
    (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569
    (by decide +kernel) )) scalar056_08)

theorem coefficient_0389_0143 :
    rowColumnCheck integerGrams directData pair0389 143 = true :=
  row_decoded_column integerGrams directData pair0389 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair0143 6 8 2 12 0 0 0 0 0 pair_query0389.permutations pair_query0143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair0143 389 143 200 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0143 holo_map200 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    2 12 8 4 1 12 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 12 2 8 204 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 12 6 204 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 2 6 4 1 20 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0802 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_0208 :
    rowColumnCheck integerGrams directData pair0389 208 = true :=
  row_decoded_column integerGrams directData pair0389 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0208 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0389 pair0208 6 8 3 13 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0389.permutations
    pair_query0208.permutations (row_hnum_of_cached_queries integerGrams directData pair0389 pair0208 389 208 200 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0389
    pair_query0208 holo_map200 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 13 8 12 2 18 25 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0405 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    13 3 8 196 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0415 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 13 6 196 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0539
    ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13 3 6 12 2 20 9 28 1 1
    (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0549 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569
    (by decide +kernel) )) scalar056_03)

theorem coefficient_0389_0268 :
    rowColumnCheck integerGrams directData pair0389 268 = true :=
  row_decoded_column integerGrams directData pair0389 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0268 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0389 pair0268 6 8 4 10 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0389.permutations
    pair_query0268.permutations (row_hnum_of_cached_queries integerGrams directData pair0389 pair0268 389 268 200 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0389 pair_query0268 holo_map200 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 10 8 136 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 10 4 8 64 1 32 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0412 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 10 6 64 1 20 22 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0822 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 10 4 6 136 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) )) scalar056_09)

theorem coefficient_0389_0331 :
    rowColumnCheck integerGrams directData pair0389 331 = true :=
  row_decoded_column integerGrams directData pair0389 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0331 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair0331 6 8 5 11 0 0 0 0 0 pair_query0389.permutations pair_query0331.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair0331 389 331 200 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0331 holo_map200 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    5 11 8 128 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 11 5 8 72 2 26 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 11 6 72 2 20 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 5 6 128 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_0389 :
    rowColumnCheck integerGrams directData pair0389 389 = true :=
  row_decoded_column integerGrams directData pair0389 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0389 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0389 pair0389 6 8 6 8 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0389.permutations
    pair_query0389.permutations (row_hnum_of_cached_queries integerGrams directData pair0389 pair0389 389 389 200 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0389
    pair_query0389 holo_map200 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 8 8 0 0 6 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0408 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0410 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 8 6 8 200 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 8 6 200 2 20 20 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0542 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    8 6 6 0 0 8 6 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0544 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0542 (by decide +kernel) )) scalar056_14)

theorem coefficient_0389_0450 :
    rowColumnCheck integerGrams directData pair0389 450 = true :=
  row_decoded_column integerGrams directData pair0389 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0450 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair0450 6 8 7 9 0 0 0 0 0 pair_query0389.permutations pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair0450 389 450 200 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    7 9 8 8 1 21 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 9 7 8 192 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 9 6 192 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 7 6 8 1 2 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_1057 :
    rowColumnCheck integerGrams directData pair0389 1057 = true :=
  row_decoded_column integerGrams directData pair0389 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair1057 6 8 18 22 0 0 0 0 0 pair_query0389.permutations pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair1057 389 1057 200 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    18 22 8 6 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0420 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 22 18 8 206 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0424 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 18 22 6 206 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 18 6 6 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query1212 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_1379 :
    rowColumnCheck integerGrams directData pair0389 1379 = true :=
  row_decoded_column integerGrams directData pair0389 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair1379 6 8 25 29 0 0 0 0 0 pair_query0389.permutations pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair1379 389 1379 200 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    25 29 8 38 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 29 25 8 238 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0431 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25 29 6 238 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29 25 6 38 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query1681 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_1652 :
    rowColumnCheck integerGrams directData pair0389 1652 = true :=
  row_decoded_column integerGrams directData pair0389 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1652 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair1652 6 8 32 36 0 0 0 0 0 pair_query0389.permutations pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair1652 389 1652 200 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    32 36 8 36 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0434 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 36 32 8 236 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0438 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 32 36 6 236 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 36 32 6 36 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_1876 :
    rowColumnCheck integerGrams directData pair0389 1876 = true :=
  row_decoded_column integerGrams directData pair0389 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair1876 6 8 39 43 0 0 0 0 0 pair_query0389.permutations pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair1876 389 1876 200 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 43 8 5 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0441 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 43 39 8 205 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0445 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 39 43 6 205 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 43 39 6 5 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_2111 :
    rowColumnCheck integerGrams directData pair0389 2111 = true :=
  row_decoded_column integerGrams directData pair0389 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair2111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair2111 6 8 49 53 0 0 0 0 0 pair_query0389.permutations pair_query2111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair2111 389 2111 200 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query2111 holo_map200 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    49 53 8 21 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 53 49 8 221 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0455 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49 53 6 221 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53 49 6 21 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query3289 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_0389_2246 :
    rowColumnCheck integerGrams directData pair0389 2246 = true :=
  row_decoded_column integerGrams directData pair0389 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair2246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0389 pair2246 6 8 59 63 0 0 0 0 0 pair_query0389.permutations pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0389 pair2246 389 2246 200 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0389 pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    59 63 8 20 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 59 8 220 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0465 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 59 63 6 220 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 63 59 6 20 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_0390_0015 :
    rowColumnCheck integerGrams directData pair0390 15 = true :=
  row_decoded_column integerGrams directData pair0390 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0015 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0390 pair0015 6 9 0 15 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0390.permutations
    pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData pair0390 pair0015 390 15 192 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0390
    pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 15 9 140 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    15 0 9 76 2 22 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0417 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 15 6 76 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0603
    ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 0 6 140 2 22 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0618 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0390_0080 :
    rowColumnCheck integerGrams directData pair0390 80 = true :=
  row_decoded_column integerGrams directData pair0390 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390 pair0080 6 9 1 14 0 0 0 0 0 pair_query0390.permutations pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0390 pair0080 390 80 192 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    14 9 132 2 18 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 14 1 9 68 1 22 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0881 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 14 6 68 1 11 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 1 6 132 2 23 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0073
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

theorem coefficient_0390_0144 :
    rowColumnCheck integerGrams directData pair0390 144 = true :=
  row_decoded_column integerGrams directData pair0390 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390 pair0144 6 9 2 13 0 0 0 0 0 pair_query0390.permutations pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0390 pair0144 390 144 192 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    2 13 9 4 1 12 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 13 2 9 196 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 13 6 196 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 2 6 4 1 21 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0842 (by decide +kernel) )) scalar065_10)

theorem coefficient_0390_0207 :
    rowColumnCheck integerGrams directData pair0390 207 = true :=
  row_decoded_column integerGrams directData pair0390 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0207 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair0207 6 9 3 12 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0390.permutations pair_query0207.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair0207 390 207 192 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0207 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 12 9 12 2 18 24 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0405 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 3 9 204 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 12 6 204 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0606 ordered_query0810
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12 3 6 12 2 21 9 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597 (by decide +kernel) )) scalar056_00)

theorem coefficient_0390_0269 :
    rowColumnCheck integerGrams directData pair0390 269 = true :=
  row_decoded_column integerGrams directData pair0390 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390 pair0269 6 9 4 11 0 0 0 0 0 pair_query0390.permutations pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0390 pair0269 390 269 192 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    4 11 9 136 1 11 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 11 4 9 72 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 11 6 72 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 4 6 136 1 22 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0881 (by decide +kernel) )) scalar065_10)

theorem coefficient_0390_0330 :
    rowColumnCheck integerGrams directData pair0390 330 = true :=
  row_decoded_column integerGrams directData pair0390 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0330 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0390 pair0330 6 9 5 10 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0390.permutations
    pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData pair0390 pair0330 390 330 192 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0390
    pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 10 9 128 1 21 22 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    10 5 9 64 1 32 31 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0412 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 10 6 64 1 21 22 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0608
    ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 5 6 128 1 32 31 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0613 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1311
    (by decide +kernel) )) scalar056_11)

theorem coefficient_0390_0390 :
    rowColumnCheck integerGrams directData pair0390 390 = true :=
  row_decoded_column integerGrams directData pair0390 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0390 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair0390 6 9 6 9 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0390.permutations pair_query0390.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair0390 390 390 192 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0390 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 9 9 0 0 6 9 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 6 9 192 2 26 26 28 1
    1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 9 6 192 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0609 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 6 6 0 0 9 6 67 1 1 7166327799605917331454024960
    7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0612 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0609 (by decide +kernel) ))
    scalar056_15)

theorem coefficient_0390_0449 :
    rowColumnCheck integerGrams directData pair0390 449 = true :=
  row_decoded_column integerGrams directData pair0390 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0449 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390 pair0449 6 9 7 8 0 0 0 0 0 pair_query0390.permutations pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0390 pair0449 390 449 192 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    7 8 9 8 1 21 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0842 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 8 7 9 200 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 8 6 200 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0610 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 7 6 8 1 12 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) )) scalar065_10)

theorem coefficient_0390_1105 :
    rowColumnCheck integerGrams directData pair0390 1105 = true :=
  row_decoded_column integerGrams directData pair0390 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1105 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair1105 6 9 19 22 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0390.permutations pair_query1105.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair1105 390 1105 192 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1105 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 22 9 14 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0421 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 22 19 9 206 3 5 10 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0424 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 19 22 6 206 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0622 ordered_query1480
    mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 22 19 6 14 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0625 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_0390_1420 :
    rowColumnCheck integerGrams directData pair0390 1420 = true :=
  row_decoded_column integerGrams directData pair0390 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1420 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair1420 6 9 26 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0390.permutations pair_query1420.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair1420 390 1420 192 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1420 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 29 9 46 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0428 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 29 26 9 238 3 5 10 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0431 ordered_query1751 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 26 29 6 238 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0629 ordered_query1949
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 29 26 6 46 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0632 ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_0390_1686 :
    rowColumnCheck integerGrams directData pair0390 1686 = true :=
  row_decoded_column integerGrams directData pair0390 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1686 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair1686 6 9 33 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0390.permutations pair_query1686.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair1686 390 1686 192 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1686 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 33 36 9 44 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0435 ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 36 33 9 236 3 5 10 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0438 ordered_query2220 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 33 36 6 236 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0636 ordered_query2418
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 36 33 6 44 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0639 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_0390_1903 :
    rowColumnCheck integerGrams directData pair0390 1903 = true :=
  row_decoded_column integerGrams directData pair0390 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1903 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair1903 6 9 40 43 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0390.permutations pair_query1903.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair1903 390 1903 192 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1903 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 43 9 13 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0442 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 40 9 205 3 5 10 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0445 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 43 6 205 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0643 ordered_query2887
    mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 40 6 13 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0646 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_0390_2128 :
    rowColumnCheck integerGrams directData pair0390 2128 = true :=
  row_decoded_column integerGrams directData pair0390 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair2128 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair2128 6 9 50 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0390.permutations pair_query2128.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair2128 390 2128 192 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query2128 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 53 9 29 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0452 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 53 50 9 221 3 5 10 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0455 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 53 6 221 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0653 ordered_query3557
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 50 6 29 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0656 ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_0390_2253 :
    rowColumnCheck integerGrams directData pair0390 2253 = true :=
  row_decoded_column integerGrams directData pair0390 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair2253 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0390
    pair2253 6 9 60 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0390.permutations pair_query2253.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0390 pair2253 390 2253 192 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0390 pair_query2253 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 63 9 28 3 3 13 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0462 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 63 60 9 220 3 5 10 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0465 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 60 63 6 220 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0663 ordered_query4227
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 63 60 6 28 3 5 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0666 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_01)

theorem coefficient_0391_0012 :
    rowColumnCheck integerGrams directData pair0391 12 = true :=
  row_decoded_column integerGrams directData pair0391 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair0012 6 10 0 12 0 0 0 0 0 pair_query0391.permutations pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair0012 391 12 64 1 12 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0
    12 10 140 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0402 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 12 0 10 204 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 12 6 204 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0670 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 0 6 140 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0006 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_0079 :
    rowColumnCheck integerGrams directData pair0391 79 = true :=
  row_decoded_column integerGrams directData pair0391 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair0079 6 10 1 13 0 0 0 0 0 pair_query0391.permutations pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair0079 391 79 64 1 12 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    13 10 132 2 18 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 13 1 10 196 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 13 6 196 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 1 6 132 2 22 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0073
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_0145 :
    rowColumnCheck integerGrams directData pair0391 145 = true :=
  row_decoded_column integerGrams directData pair0391 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair0145 6 10 2 14 0 0 0 0 0 pair_query0391.permutations pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair0145 391 145 64 1 12 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    14 10 4 1 12 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0512 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 14 2 10 68 1 22 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0882
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 14 6 68 1 12 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 2 6 4 1 22 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0882 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_0210 :
    rowColumnCheck integerGrams directData pair0391 210 = true :=
  row_decoded_column integerGrams directData pair0391 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair0210 6 10 3 15 0 0 0 0 0 pair_query0391.permutations pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair0210 391 210 64 1 12 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    15 10 12 2 18 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 15 3 10 76 2 22 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 15 6 76 2 18 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 3 6 12 2 22 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_0266 :
    rowColumnCheck integerGrams directData pair0391 266 = true :=
  row_decoded_column integerGrams directData pair0391 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0266 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair0266 6 10 4 8 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0391.permutations
    pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair0266 391 266 64 1 12 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 8 10 136 1 11 2 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0406 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0442 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 8 4 10 200 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0410 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 8 6 200 2 21 20 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0674 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 8 4 6 136 1 12 1 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0678 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0481 (by decide +kernel) )) scalar065_11)

theorem coefficient_0391_0329 :
    rowColumnCheck integerGrams directData pair0391 329 = true :=
  row_decoded_column integerGrams directData pair0391 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0329 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair0329 6 10 5 9 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0391.permutations
    pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair0329 391 329 64 1 12 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0391
    pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 9 10 128 1 21 32 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0872 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    9 5 10 192 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0411 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 9 6 192 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0675
    ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 5 6 128 1 22 31 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0679 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0911
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0391_0391 :
    rowColumnCheck integerGrams directData pair0391 391 = true :=
  row_decoded_column integerGrams directData pair0391 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0391 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391
    pair0391 6 10 6 10 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0391.permutations pair_query0391.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0391 pair0391 391 391 64 1 12 12 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0391 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 10 10 0 0 6 10 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 6
    10 64 1 32 32 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 10 6 64 1 22 22 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0676
    ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0902 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 6 6 0 0 10 6 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0680 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0676 (by decide +kernel) )) scalar065_14)

theorem coefficient_0391_0452 :
    rowColumnCheck integerGrams directData pair0391 452 = true :=
  row_decoded_column integerGrams directData pair0391 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0452 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair0452 6 10 7 11 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0391.permutations
    pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair0452 391 452 64 1 12 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0391
    pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 11 10 8 1 21 32 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0409 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0872 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    11 7 10 72 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0413 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 11 6 72 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 7 6 8 1 22 31 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0911 (by decide +kernel) )) scalar065_13)

theorem coefficient_0391_0958 :
    rowColumnCheck integerGrams directData pair0391 958 = true :=
  row_decoded_column integerGrams directData pair0391 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair0958 6 10 16 22 0 0 0 0 0 pair_query0391.permutations pair_query0958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair0958 391 958 64 1 12 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0958 holo_map064 holo_dim1 holo_nums1 entry_holo1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    16 22 10 142 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 22 16 10 206 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0424 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 16 22 6 206 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 16 6 142 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0692 ordered_query1078 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_1151 :
    rowColumnCheck integerGrams directData pair0391 1151 = true :=
  row_decoded_column integerGrams directData pair0391 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1151 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair1151 6 10 20 21 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0391.permutations
    pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair1151 391 1151 64 1 12 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 21 10 138 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0422 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 21 20 10 202 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0423 ordered_query1350 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 21 6 202 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0690 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 21 20 6 138 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0691 ordered_query1346 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0391_1294 :
    rowColumnCheck integerGrams directData pair0391 1294 = true :=
  row_decoded_column integerGrams directData pair0391 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair1294 6 10 23 29 0 0 0 0 0 pair_query0391.permutations pair_query1294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair1294 391 1294 64 1 12 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1294 holo_map064 holo_dim1 holo_nums1 entry_holo1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    23 29 10 174 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 29 23 10 238 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0431 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 23 29 6 238 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 23 6 174 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0699 ordered_query1547 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_1459 :
    rowColumnCheck integerGrams directData pair0391 1459 = true :=
  row_decoded_column integerGrams directData pair0391 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1459 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair1459 6 10 27 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0391.permutations
    pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair1459 391 1459 64 1 12 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 28 10 170 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0429 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 28 27 10 234 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0430 ordered_query1819 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 28 6 234 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0697 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 28 27 6 170 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0698 ordered_query1815 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0391_1581 :
    rowColumnCheck integerGrams directData pair0391 1581 = true :=
  row_decoded_column integerGrams directData pair0391 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair1581 6 10 30 36 0 0 0 0 0 pair_query0391.permutations pair_query1581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair1581 391 1581 64 1 12 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1581 holo_map064 holo_dim1 holo_nums1 entry_holo1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    30 36 10 172 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 36 30 10 236 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0438 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 30 36 6 236 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 30 6 172 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0706 ordered_query2016 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_1718 :
    rowColumnCheck integerGrams directData pair0391 1718 = true :=
  row_decoded_column integerGrams directData pair0391 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1718 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair1718 6 10 34 35 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0391.permutations
    pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair1718 391 1718 64 1 12 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 35 10 168 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0436 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 35 34 10 232 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0437 ordered_query2288 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34 35 6 232 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0704 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 34 6 168 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0705 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0391_1819 :
    rowColumnCheck integerGrams directData pair0391 1819 = true :=
  row_decoded_column integerGrams directData pair0391 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair1819 6 10 37 43 0 0 0 0 0 pair_query0391.permutations pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair1819 391 1819 64 1 12 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 43 10 141 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 43 37 10 205 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0445 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 37 43 6 205 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 37 6 141 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0713 ordered_query2485 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_1928 :
    rowColumnCheck integerGrams directData pair0391 1928 = true :=
  row_decoded_column integerGrams directData pair0391 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1928 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair1928 6 10 41 42 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0391.permutations
    pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair1928 391 1928 64 1 12 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 42 10 137 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0443 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 42 41 10 201 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0444 ordered_query2757 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 42 6 201 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0711 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 42 41 6 137 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0712 ordered_query2753 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0391_2074 :
    rowColumnCheck integerGrams directData pair0391 2074 = true :=
  row_decoded_column integerGrams directData pair0391 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair2074 6 10 47 53 0 0 0 0 0 pair_query0391.permutations pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair2074 391 2074 64 1 12 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    47 53 10 157 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 53 47 10 221 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0455 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 47 53 6 221 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 47 6 157 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0723 ordered_query3155 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_2143 :
    rowColumnCheck integerGrams directData pair0391 2143 = true :=
  row_decoded_column integerGrams directData pair0391 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2143 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair2143 6 10 51 52 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0391.permutations
    pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair2143 391 2143 64 1 12 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 52 10 153 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0453 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 52 51 10 217 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0454 ordered_query3427 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 52 6 217 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0721 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 52 51 6 153 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0722 ordered_query3423 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0391_2229 :
    rowColumnCheck integerGrams directData pair0391 2229 = true :=
  row_decoded_column integerGrams directData pair0391 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0391 pair2229 6 10 57 63 0 0 0 0 0 pair_query0391.permutations pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0391 pair2229 391 2229 64 1 12 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0391 pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    57 63 10 156 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 57 10 220 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0465 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 57 63 6 220 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 57 6 156 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0733 ordered_query3825 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0391_2258 :
    rowColumnCheck integerGrams directData pair0391 2258 = true :=
  row_decoded_column integerGrams directData pair0391 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2258 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0391 pair2258 6 10 61 62 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0391.permutations
    pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData pair0391 pair2258 391 2258 64 1 12 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0391 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 62 10 152 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0463 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 62 61 10 216 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0464 ordered_query4097 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61 62 6 216 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0731 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 61 6 152 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0732 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0392_0013 :
    rowColumnCheck integerGrams directData pair0392 13 = true :=
  row_decoded_column integerGrams directData pair0392 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0013 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0392
    pair0013 6 11 0 13 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0392.permutations pair_query0013.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0392 pair0013 392 13 72 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0013 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 13 11 140 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query0402 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 0 11 196 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 13 6 196 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0737 ordered_query0877
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 0 6 140 2 23 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644 (by decide +kernel) )) scalar056_04)

theorem coefficient_0392_0078 :
    rowColumnCheck integerGrams directData pair0392 78 = true :=
  row_decoded_column integerGrams directData pair0392 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0078 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair0078 6 11 1 12 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0392.permutations
    pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair0078 392 78 72 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 12 11 132 2 18 24 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0403 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    12 1 11 204 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0414 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 12 6 204 2 19 24 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0738 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 1 6 132 2 21 9 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0749 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) )) scalar056_12)

theorem coefficient_0392_0146 :
    rowColumnCheck integerGrams directData pair0392 146 = true :=
  row_decoded_column integerGrams directData pair0392 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0392 pair0146 6 11 2 15 0 0 0 0 0 pair_query0392.permutations pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0392 pair0146 392 146 72 2 13 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    15 11 4 1 12 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 15 2 11 76 2 22 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 15 6 76 2 19 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 2 6 4 1 23 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0922 (by decide +kernel) )) scalar065_10)

theorem coefficient_0392_0209 :
    rowColumnCheck integerGrams directData pair0392 209 = true :=
  row_decoded_column integerGrams directData pair0392 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0392 pair0209 6 11 3 14 0 0 0 0 0 pair_query0392.permutations pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0392 pair0209 392 209 72 2 13 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    14 11 12 2 18 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 14 3 11 68 1 22 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0883 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 14 6 68 1 13 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 3 6 12 2 23 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

theorem coefficient_0392_0267 :
    rowColumnCheck integerGrams directData pair0392 267 = true :=
  row_decoded_column integerGrams directData pair0392 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0392 pair0267 6 11 4 9 0 0 0 0 0 pair_query0392.permutations pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0392 pair0267 392 267 72 2 13 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    6 4 9 11 136 1 11 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 9 4 11 192 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 9 6 192 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 4 6 136 1 32 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0392_0328 :
    rowColumnCheck integerGrams directData pair0392 328 = true :=
  row_decoded_column integerGrams directData pair0392 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0328 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0392 pair0328 6 11 5 8 0 0 0 0 0 pair_query0392.permutations pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0392 pair0328 392 328 72 2 13 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    6 5 8 11 128 1 21 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0842 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 8 5 11 200 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 8 6 200 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0742 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 5 6 128 1 12 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) )) scalar065_10)

theorem coefficient_0392_0392 :
    rowColumnCheck integerGrams directData pair0392 392 = true :=
  row_decoded_column integerGrams directData pair0392 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0392 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0392
    pair0392 6 11 6 11 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0392.permutations pair_query0392.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0392 pair0392 392 392 72 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0392 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 11 11 0 0 6 11 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 6
    11 72 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 11 6 72 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0743
    ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 6 6 0 0 11 6 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0748 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0743 (by decide +kernel) )) scalar056_15)

theorem coefficient_0392_0451 :
    rowColumnCheck integerGrams directData pair0392 451 = true :=
  row_decoded_column integerGrams directData pair0392 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0451 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0392 pair0451 6 11 7 10 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0392.permutations
    pair_query0451.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair0451 392 451 72 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query0392 pair_query0451 holo_map072 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 10 11 8 1 21 22 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0409 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 10 7 11 64 1 32 33 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0412 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 10 6 64 1 23 22 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0744 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0942 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 10 7 6 8 1 32 31 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0747 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1311 (by decide +kernel) )) scalar056_11)

theorem coefficient_0392_1008 :
    rowColumnCheck integerGrams directData pair0392 1008 = true :=
  row_decoded_column integerGrams directData pair0392 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1008 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair1008 6 11 17 22 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0392.permutations
    pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair1008 392 1008 72 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 22 11 134 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0419 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    22 17 11 206 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0424 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 22 6 206 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0754 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    22 17 6 134 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0759 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_0392_1337 :
    rowColumnCheck integerGrams directData pair0392 1337 = true :=
  row_decoded_column integerGrams directData pair0392 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1337 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair1337 6 11 24 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0392.permutations
    pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair1337 392 1337 72 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 24 29 11 166 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0426 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    29 24 11 238 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0431 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 29 6 238 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0761 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    29 24 6 166 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0766 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_0392_1617 :
    rowColumnCheck integerGrams directData pair0392 1617 = true :=
  row_decoded_column integerGrams directData pair0392 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1617 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair1617 6 11 31 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0392.permutations
    pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair1617 392 1617 72 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 31 36 11 164 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0433 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    36 31 11 236 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0438 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 36 6 236 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0768 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    36 31 6 164 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0773 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_0392_1848 :
    rowColumnCheck integerGrams directData pair0392 1848 = true :=
  row_decoded_column integerGrams directData pair0392 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1848 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair1848 6 11 38 43 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0392.permutations
    pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair1848 392 1848 72 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 43 11 133 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0440 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    43 38 11 205 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0445 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 43 6 205 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0775 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    43 38 6 133 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0780 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_0392_2093 :
    rowColumnCheck integerGrams directData pair0392 2093 = true :=
  row_decoded_column integerGrams directData pair0392 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair2093 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair2093 6 11 48 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0392.permutations
    pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair2093 392 2093 72 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 53 11 149 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0450 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    53 48 11 221 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0455 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 53 6 221 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0785 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    53 48 6 149 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0790 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_0392_2238 :
    rowColumnCheck integerGrams directData pair0392 2238 = true :=
  row_decoded_column integerGrams directData pair0392 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair2238 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0392 pair2238 6 11 58 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0392.permutations
    pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData pair0392 pair2238 392 2238 72 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0392
    pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 63 11 148 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0460 ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    63 58 11 220 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0465 ordered_query3897 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 58 63 6 220 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0795 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    63 58 6 148 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0800 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_0393_0010 :
    rowColumnCheck integerGrams directData pair0393 10 = true :=
  row_decoded_column integerGrams directData pair0393 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair0010 6 12 0 10 0 0 0 0 0 pair_query0393.permutations pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair0010 393 10 204 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0
    10 12 140 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0402 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 10 0 12 64 1 32 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 10 6 64 1 10 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 0 6 140 2 24 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query0006 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_0077 :
    rowColumnCheck integerGrams directData pair0393 77 = true :=
  row_decoded_column integerGrams directData pair0393 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0077 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0393 pair0077 6 12 1 11 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0393.permutations
    pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData pair0393 pair0077 393 77 204 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0393
    pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 11 12 132 2 18 21 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0403 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    11 1 12 72 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0413 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 11 6 72 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0805
    ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 1 6 132 2 24 9 28 1 (-1)
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0815 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) )) scalar056_03)

theorem coefficient_0393_0139 :
    rowColumnCheck integerGrams directData pair0393 139 = true :=
  row_decoded_column integerGrams directData pair0393 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair0139 6 12 2 8 0 0 0 0 0 pair_query0393.permutations pair_query0139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair0139 393 139 204 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0139 holo_map204 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    2 8 12 4 1 12 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 8 2 12 200 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 8 6 200 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 2 6 4 1 30 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1202 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_0204 :
    rowColumnCheck integerGrams directData pair0393 204 = true :=
  row_decoded_column integerGrams directData pair0393 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0204 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393
    pair0204 6 12 3 9 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query0393.permutations pair_query0204.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0393 pair0204 393 204 204 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0204
    holo_map204 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 9 12 12 2 18 21 28 1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query0405 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 3 12 192 2 26 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0729
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 9 6 192 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0609 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 3 6 12 2 24 9 28 1 1 34243527198477718498674462165
    34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0813 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_08)

theorem coefficient_0393_0272 :
    rowColumnCheck integerGrams directData pair0393 272 = true :=
  row_decoded_column integerGrams directData pair0393 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0272 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0393 pair0272 6 12 4 14 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0393.permutations
    pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData pair0393 pair0272 393 272 204 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0393 pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 14 12 136 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 14 4 12 68 1 22 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0416 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0900 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 14 6 68 1 30 32 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0808 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 14 4 6 136 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) )) scalar056_09)

theorem coefficient_0393_0335 :
    rowColumnCheck integerGrams directData pair0393 335 = true :=
  row_decoded_column integerGrams directData pair0393 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair0335 6 12 5 15 0 0 0 0 0 pair_query0393.permutations pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair0335 393 335 204 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    5 15 12 128 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 15 5 12 76 2 22 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 15 6 76 2 24 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query1011 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 5 6 128 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query0819 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_0393 :
    rowColumnCheck integerGrams directData pair0393 393 = true :=
  row_decoded_column integerGrams directData pair0393 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0393 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0393 pair0393 6 12 6 12 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0393.permutations
    pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData pair0393 pair0393 393 393 204 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0393
    pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 12 12 0 0 6 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0408 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 12 6 12 204 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 12 6 204 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0810 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    12 6 6 0 0 12 6 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0816 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0810 (by decide +kernel) )) scalar056_14)

theorem coefficient_0393_0454 :
    rowColumnCheck integerGrams directData pair0393 454 = true :=
  row_decoded_column integerGrams directData pair0393 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0454 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair0454 6 12 7 13 0 0 0 0 0 pair_query0393.permutations pair_query0454.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair0454 393 454 204 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0454 holo_map204 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    7 13 12 8 1 21 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 13 7 12 196 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 13 6 196 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 7 6 8 1 3 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_1056 :
    rowColumnCheck integerGrams directData pair0393 1056 = true :=
  row_decoded_column integerGrams directData pair0393 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1056 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair1056 6 12 18 21 0 0 0 0 0 pair_query0393.permutations pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair1056 393 1056 204 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    18 21 12 6 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0420 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 21 18 12 202 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0423 ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 18 21 6 202 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0822 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 21 18 6 6 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query1212 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
