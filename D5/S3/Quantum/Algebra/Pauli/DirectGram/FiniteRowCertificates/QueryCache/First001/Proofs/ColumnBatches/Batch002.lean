/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch002.coefficient_0073_0514
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0073_0514 :
    rowColumnCheck integerGrams directData pair0073 514 = true :=
  row_decoded_column integerGrams directData pair0073 pair0514 514 pair_query0514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0514 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0073 pair0514 1 7 8 14 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0073.permutations
    pair_query0514.permutations (row_hnum_of_cached_queries integerGrams directData pair0073 pair0514 73 514 140 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0073
    pair_query0514 holo_map140 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 14 7 76 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0075 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    14 8 7 192 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0081 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 14 1 192 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0477 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    14 8 1 76 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0483 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0073_0573 :
    rowColumnCheck integerGrams directData pair0073 573 = true :=
  row_decoded_column integerGrams directData pair0073 pair0573 573 pair_query0573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0573 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair0573 1 7 9 15 0 0 0 0 0 pair_query0073.permutations pair_query0573.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair0573 73 573 140 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query0573 holo_map140 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    1 9 15 7 68 1 1 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 15 9 7 200 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 15 1 200 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0478 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 9 1 68 1 23 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query0604 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_0627 :
    rowColumnCheck integerGrams directData pair0073 627 = true :=
  row_decoded_column integerGrams directData pair0073 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0627 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073
    pair0627 1 7 10 12 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0073.permutations pair_query0627.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0073 pair0627 73 627 140 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0073 pair_query0627 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 12 7 196 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0077 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 12 10 7 72 2 1 22 28 1
    (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 12 1 72 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0479 ordered_query0805
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 10 1 196 2 21 18 28 (-1) (-1) 34242231940427512342629963675
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_01)

theorem coefficient_0073_0684 :
    rowColumnCheck integerGrams directData pair0073 684 = true :=
  row_decoded_column integerGrams directData pair0073 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair0684 1 7 11 13 0 0 0 0 0 pair_query0073.permutations pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair0684 73 684 140 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    1 11 13 7 204 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 13 11 7 64 1 1 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 13 1 64 1 33 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 11 1 204 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0738 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_1055 :
    rowColumnCheck integerGrams directData pair0073 1055 = true :=
  row_decoded_column integerGrams directData pair0073 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair1055 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair1055 1 7 18 20 0 0 0 0 0 pair_query0073.permutations pair_query1055.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair1055 73 1055 140 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query1055 holo_map140 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    18 20 7 130 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 20 18 7 14 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0087 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 20 1 14 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0487 ordered_query1341 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 18 1 130 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0489 ordered_query1207 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_1377 :
    rowColumnCheck integerGrams directData pair0073 1377 = true :=
  row_decoded_column integerGrams directData pair0073 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair1377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair1377 1 7 25 27 0 0 0 0 0 pair_query0073.permutations pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair1377 73 1377 140 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    25 27 7 162 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 27 25 7 46 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0094 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 27 1 46 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0494 ordered_query1810 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 25 1 162 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1676 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_1650 :
    rowColumnCheck integerGrams directData pair0073 1650 = true :=
  row_decoded_column integerGrams directData pair0073 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair1650 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair1650 1 7 32 34 0 0 0 0 0 pair_query0073.permutations pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair1650 73 1650 140 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    32 34 7 160 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 34 32 7 44 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0101 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 34 1 44 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0501 ordered_query2279 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 32 1 160 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0503 ordered_query2145
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_1874 :
    rowColumnCheck integerGrams directData pair0073 1874 = true :=
  row_decoded_column integerGrams directData pair0073 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair1874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair1874 1 7 39 41 0 0 0 0 0 pair_query0073.permutations pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair1874 73 1874 140 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    39 41 7 129 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 41 39 7 13 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 41 1 13 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0508 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 39 1 129 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query2614 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_2109 :
    rowColumnCheck integerGrams directData pair0073 2109 = true :=
  row_decoded_column integerGrams directData pair0073 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair2109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair2109 1 7 49 51 0 0 0 0 0 pair_query0073.permutations pair_query2109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair2109 73 2109 140 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query2109 holo_map140 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    49 51 7 145 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 51 49 7 29 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 51 1 29 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0518 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 49 1 145 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query3284 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_2244 :
    rowColumnCheck integerGrams directData pair0073 2244 = true :=
  row_decoded_column integerGrams directData pair0073 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair2244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair2244 1 7 59 61 0 0 0 0 0 pair_query0073.permutations pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair2244 73 2244 140 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    59 61 7 144 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 59 7 28 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 61 1 28 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0528 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 59 1 144 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0074_0009 :
    rowColumnCheck integerGrams directData pair0074 9 = true :=
  row_decoded_column integerGrams directData pair0074 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0009 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0074 pair0009 1 8 0 9 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0074.permutations
    pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair0009 74 9 76 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 9 8 8 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    9 0 8 68 1 1 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0076 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 9 1 68 1 10 11 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0536
    ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 0 1 8 1 2 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0545 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0080
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0074_0074 :
    rowColumnCheck integerGrams directData pair0074 74 = true :=
  row_decoded_column integerGrams directData pair0074 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0074 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0074
    pair0074 1 8 1 8 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0074.permutations pair_query0074.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0074 pair0074 74 74 76 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0074 pair_query0074 holo_map076 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 8 8 0 0 1 8 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0068
    ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 1 8 76 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 8 1 76 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0537 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 1 1 0 0 8 1 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0537 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0074_0142 :
    rowColumnCheck integerGrams directData pair0074 142 = true :=
  row_decoded_column integerGrams directData pair0074 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0142 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0074 pair0142 1 8 2 11 0 0 0 0 0 pair_query0074.permutations pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0074 pair0142 74 142 76 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0074 pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 11 8
    128 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 11 2 8 204 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 2 11 1 204 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 2 1 128 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0135 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) )) scalar065_10)

theorem coefficient_0074_0205 :
    rowColumnCheck integerGrams directData pair0074 205 = true :=
  row_decoded_column integerGrams directData pair0074 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0074 pair0205 1 8 3 10 0 0 0 0 0 pair_query0074.permutations pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0074 pair0205 74 205 76 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0074 pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 10 8
    136 1 20 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 10 3 8 196 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 3 10 1 196 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0539 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 3 1 136 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0202 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )) scalar065_10)

theorem coefficient_0074_0271 :
    rowColumnCheck integerGrams directData pair0074 271 = true :=
  row_decoded_column integerGrams directData pair0074 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0271 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0074 pair0271 1 8 4 13 0 0 0 0 0 pair_query0074.permutations pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0074 pair0271 74 271 76 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0074 pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4
    13 8 12 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 13 4 8 64 1 1 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0070 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 4 13 1 64 1 20 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0811 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13 4 1 12 2 20 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0074_0332 :
    rowColumnCheck integerGrams directData pair0074 332 = true :=
  row_decoded_column integerGrams directData pair0074 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0332 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0074 pair0332 1 8 5 12 0 0 0 0 0 pair_query0074.permutations pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0074 pair0332 74 332 76 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0074 pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    12 8 4 1 1 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 12 5 8 72 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 5 12 1 72 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 5 1 4 1 20 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0811 (by decide +kernel) )) scalar065_10)

theorem coefficient_0074_0396 :
    rowColumnCheck integerGrams directData pair0074 396 = true :=
  row_decoded_column integerGrams directData pair0074 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0396 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0074
    pair0396 1 8 6 15 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0074.permutations pair_query0396.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0074 pair0396 74 396 76 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0074 pair_query0396 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6 15 8 132 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0073 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 15 6 8 200 2 8 25 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 15 1 200 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0542 ordered_query1006
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15 6 1 132 2 20 18 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_00)

theorem coefficient_0074_0455 :
    rowColumnCheck integerGrams directData pair0074 455 = true :=
  row_decoded_column integerGrams directData pair0074 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair0455 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0074 pair0455 1 8 7 14 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0074.permutations
    pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair0455 74 455 76 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7 14 8 140 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0074 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    14 7 8 192 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0081 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 14 1 192 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0543 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    14 7 1 140 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0550 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0074_1007 :
    rowColumnCheck integerGrams directData pair0074 1007 = true :=
  row_decoded_column integerGrams directData pair0074 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair1007 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0074 pair1007 1 8 17 21 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0074.permutations
    pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair1007 74 1007 76 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17 21 8 2 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0084 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 21 17 8 78 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0088 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 17 21 1 78 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0553 ordered_query1408 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 17 1 2 1 5 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0211 (by decide +kernel) )) scalar063_03)

theorem coefficient_0074_1336 :
    rowColumnCheck integerGrams directData pair0074 1336 = true :=
  row_decoded_column integerGrams directData pair0074 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair1336 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0074 pair1336 1 8 24 28 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0074.permutations
    pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair1336 74 1336 76 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 28 8 34 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0091 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 28 24 8 110 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0095 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 24 28 1 110 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0560 ordered_query1877 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 24 1 34 1 5 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0211 (by decide +kernel) )) scalar063_03)

theorem coefficient_0074_1616 :
    rowColumnCheck integerGrams directData pair0074 1616 = true :=
  row_decoded_column integerGrams directData pair0074 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair1616 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0074 pair1616 1 8 31 35 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0074.permutations
    pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair1616 74 1616 76 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 35 8 32 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0098 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 35 31 8 108 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0102 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 31 35 1 108 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0567 ordered_query2346 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 31 1 32 1 5 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0571 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0211 (by decide +kernel) )) scalar063_03)

theorem coefficient_0074_1847 :
    rowColumnCheck integerGrams directData pair0074 1847 = true :=
  row_decoded_column integerGrams directData pair0074 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair1847 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0074 pair1847 1 8 38 42 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0074.permutations
    pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair1847 74 1847 76 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 42 8 1 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0105 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 42 38 8 77 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0109 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 38 42 1 77 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0574 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 38 1 1 1 5 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0578 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0211 (by decide +kernel) )) scalar063_03)

theorem coefficient_0074_2092 :
    rowColumnCheck integerGrams directData pair0074 2092 = true :=
  row_decoded_column integerGrams directData pair0074 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair2092 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0074 pair2092 1 8 48 52 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0074.permutations
    pair_query2092.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair2092 74 2092 76 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query2092 holo_map076 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 52 8 17 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0115 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 52 48 8 93 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0119 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 48 52 1 93 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0584 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    52 48 1 17 1 5 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0588 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0211 (by decide +kernel) )) scalar063_03)

theorem coefficient_0074_2237 :
    rowColumnCheck integerGrams directData pair0074 2237 = true :=
  row_decoded_column integerGrams directData pair0074 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0074 pair2237 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0074 pair2237 1 8 58 62 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0074.permutations
    pair_query2237.permutations (row_hnum_of_cached_queries integerGrams directData pair0074 pair2237 74 2237 76 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0074
    pair_query2237 holo_map076 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 62 8 16 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0125 ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 62 58 8 92 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0129 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 58 62 1 92 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0594 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    62 58 1 16 1 5 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0211 (by decide +kernel) )) scalar063_03)

theorem coefficient_0075_0008 :
    rowColumnCheck integerGrams directData pair0075 8 = true :=
  row_decoded_column integerGrams directData pair0075 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0008 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0075 pair0008 1 9 0 8 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0075.permutations
    pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData pair0075 pair0008 75 8 68 1 1 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0075
    pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 8 9 8 1 10 2 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    8 0 9 76 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0075 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 8 1 76 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0603
    ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 0 1 8 1 12 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0611 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0480
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0075_0075 :
    rowColumnCheck integerGrams directData pair0075 75 = true :=
  row_decoded_column integerGrams directData pair0075 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0075 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0075 pair0075 1 9 1 9 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0075.permutations
    pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData pair0075 pair0075 75 75 68 1 1 1 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0075
    pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 9 9 0 0 1 9 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0076 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 9 1 9 68 1 1 1 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 9 1 68 1 11 11 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0604 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    9 1 1 0 0 9 1 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0612 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0604 (by decide +kernel) )) scalar057_06)

theorem coefficient_0075_0141 :
    rowColumnCheck integerGrams directData pair0075 141 = true :=
  row_decoded_column integerGrams directData pair0075 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0141 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0075 pair0141 1 9 2 10 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0075.permutations
    pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData pair0075 pair0141 75 141 68 1 1 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0075
    pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 10 9 128 1 30 22 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0069 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 10 2 9 196 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0077 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 10 1 196 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0605 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 10 2 1 128 1 32 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0613 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1300 (by decide +kernel) )) scalar057_01)

theorem coefficient_0075_0206 :
    rowColumnCheck integerGrams directData pair0075 206 = true :=
  row_decoded_column integerGrams directData pair0075 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0206 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0075 pair0206 1 9 3 11 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0075.permutations
    pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData pair0075 pair0206 75 206 68 1 1 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0075
    pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 11 9 136 1 20 32 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0070 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 11 3 9 204 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0078 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 11 1 204 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0606 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 11 3 1 136 1 22 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0614 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0910 (by decide +kernel) )) scalar057_01)

theorem coefficient_0075_0270 :
    rowColumnCheck integerGrams directData pair0075 270 = true :=
  row_decoded_column integerGrams directData pair0075 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair0270 1 9 4 12 0 0 0 0 0 pair_query0075.permutations pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair0270 75 270 68 1 1 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4
    12 9 12 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 12 4 9 72 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 4 12 1 72 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12 4 1 12 2 21 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_0333 :
    rowColumnCheck integerGrams directData pair0075 333 = true :=
  row_decoded_column integerGrams directData pair0075 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair0333 1 9 5 13 0 0 0 0 0 pair_query0075.permutations pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair0333 75 333 68 1 1 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    13 9 4 1 1 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 13 5 9 64 1 1 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0071 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 5 13 1 64 1 21 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0851 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 5 1 4 1 21 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0851 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_0395 :
    rowColumnCheck integerGrams directData pair0075 395 = true :=
  row_decoded_column integerGrams directData pair0075 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair0395 1 9 6 14 0 0 0 0 0 pair_query0075.permutations pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair0395 75 395 68 1 1 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6
    14 9 132 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 14 6 9 192 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 14 1 192 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 6 1 132 2 23 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0403
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_0456 :
    rowColumnCheck integerGrams directData pair0075 456 = true :=
  row_decoded_column integerGrams directData pair0075 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair0456 1 9 7 15 0 0 0 0 0 pair_query0075.permutations pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair0456 75 456 68 1 1 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7
    15 9 140 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 15 7 9 200 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 15 1 200 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0610 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 7 1 140 2 22 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0470
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_0957 :
    rowColumnCheck integerGrams directData pair0075 957 = true :=
  row_decoded_column integerGrams directData pair0075 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair0957 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075
    pair0957 1 9 16 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0075.permutations pair_query0957.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0075 pair0957 75 957 68 1 1 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0075 pair_query0957 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 21 9 10 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0083 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 21 16 9 78 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0088 ordered_query1081 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 16 21 1 78 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0619 ordered_query1408 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 16 1 10 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0624 ordered_query1073 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0075_1152 :
    rowColumnCheck integerGrams directData pair0075 1152 = true :=
  row_decoded_column integerGrams directData pair0075 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair1152 1 9 20 22 0 0 0 0 0 pair_query0075.permutations pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair1152 75 1152 68 1 1 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    20 22 9 14 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0087 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 22 20 9 74 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0089 ordered_query1349 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 20 22 1 74 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0623 ordered_query1475 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 22 20 1 14 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0625 ordered_query1341 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_1293 :
    rowColumnCheck integerGrams directData pair0075 1293 = true :=
  row_decoded_column integerGrams directData pair0075 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1293 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075
    pair1293 1 9 23 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0075.permutations pair_query1293.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0075 pair1293 75 1293 68 1 1 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1293 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23 28 9 42 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0090 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 28 23 9 110 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0095 ordered_query1550 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 23 28 1 110 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0626 ordered_query1877 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 23 1 42 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0631 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0075_1460 :
    rowColumnCheck integerGrams directData pair0075 1460 = true :=
  row_decoded_column integerGrams directData pair0075 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair1460 1 9 27 29 0 0 0 0 0 pair_query0075.permutations pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair1460 75 1460 68 1 1 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    27 29 9 46 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0094 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 29 27 9 106 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0096 ordered_query1818 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 27 29 1 106 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0630 ordered_query1944 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 29 27 1 46 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0632 ordered_query1810 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_1580 :
    rowColumnCheck integerGrams directData pair0075 1580 = true :=
  row_decoded_column integerGrams directData pair0075 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1580 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075
    pair1580 1 9 30 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0075.permutations pair_query1580.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0075 pair1580 75 1580 68 1 1 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1580 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 30 35 9 40 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0097 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 35
    30 9 108 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0102 ordered_query2019 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 30 35 1 108 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0633
    ordered_query2346 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 30 1 40 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0638 ordered_query2011 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0075_1719 :
    rowColumnCheck integerGrams directData pair0075 1719 = true :=
  row_decoded_column integerGrams directData pair0075 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair1719 1 9 34 36 0 0 0 0 0 pair_query0075.permutations pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair1719 75 1719 68 1 1 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    34 36 9 44 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0101 ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 36 34 9 104 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0103 ordered_query2287 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 34 36 1 104 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0637 ordered_query2413 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 36 34 1 44 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0639 ordered_query2279 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_1818 :
    rowColumnCheck integerGrams directData pair0075 1818 = true :=
  row_decoded_column integerGrams directData pair0075 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1818 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075
    pair1818 1 9 37 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0075.permutations pair_query1818.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0075 pair1818 75 1818 68 1 1 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1818 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 42 9 9 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0104 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 42 37 9 77 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0109 ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 37 42 1 77 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0640 ordered_query2815 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 37 1 9 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0645 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0075_1929 :
    rowColumnCheck integerGrams directData pair0075 1929 = true :=
  row_decoded_column integerGrams directData pair0075 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair1929 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair1929 1 9 41 43 0 0 0 0 0 pair_query0075.permutations pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair1929 75 1929 68 1 1 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    41 43 9 13 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 43 41 9 73 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 43 1 73 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0644 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 41 1 13 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0646 ordered_query2748 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_2073 :
    rowColumnCheck integerGrams directData pair0075 2073 = true :=
  row_decoded_column integerGrams directData pair0075 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair2073 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075
    pair2073 1 9 47 52 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0075.permutations pair_query2073.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0075 pair2073 75 2073 68 1 1 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0075 pair_query2073 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 52 9 25 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0114 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 52 47 9 93 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0119 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 47 52 1 93 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0650 ordered_query3485 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 47 1 25 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0655 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0075_2144 :
    rowColumnCheck integerGrams directData pair0075 2144 = true :=
  row_decoded_column integerGrams directData pair0075 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair2144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair2144 1 9 51 53 0 0 0 0 0 pair_query0075.permutations pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair2144 75 2144 68 1 1 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    51 53 9 29 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 53 51 9 89 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 51 53 1 89 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0654 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 51 1 29 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0656 ordered_query3418 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0075_2228 :
    rowColumnCheck integerGrams directData pair0075 2228 = true :=
  row_decoded_column integerGrams directData pair0075 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair2228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075
    pair2228 1 9 57 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0075.permutations pair_query2228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0075 pair2228 75 2228 68 1 1 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0075 pair_query2228 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57 62 9 24 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0124 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 62
    57 9 92 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0129 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 57 62 1 92 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0660 ordered_query4155 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 57 1 24 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0665 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0075_2259 :
    rowColumnCheck integerGrams directData pair0075 2259 = true :=
  row_decoded_column integerGrams directData pair0075 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0075 pair2259 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0075 pair2259 1 9 61 63 0 0 0 0 0 pair_query0075.permutations pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0075 pair2259 75 2259 68 1 1 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0075 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    61 63 9 28 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 63 61 9 88 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 61 63 1 88 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0664 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 63 61 1 28 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0666 ordered_query4088 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_0011 :
    rowColumnCheck integerGrams directData pair0076 11 = true :=
  row_decoded_column integerGrams directData pair0076 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0011 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair0011 1 10 0 11 0 0 0 0 0 pair_query0076.permutations pair_query0011.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair0011 76 11 196 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query0011 holo_map196 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    11 10 8 1 10 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0432 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 11 0 10 204 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 11 1 204 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0670 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 0 1 8 1 22 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0880 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_0076 :
    rowColumnCheck integerGrams directData pair0076 76 = true :=
  row_decoded_column integerGrams directData pair0076 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0076 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0076 pair0076 1 10 1 10 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0076.permutations
    pair_query0076.permutations (row_hnum_of_cached_queries integerGrams directData pair0076 pair0076 76 76 196 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0076
    pair_query0076 holo_map196 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 10 10 0 0 1 10 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 10 1 10 196 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 10 1 196 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0671 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    10 1 1 0 0 10 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0680 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0671 (by decide +kernel) )) scalar047_03)

theorem coefficient_0076_0140 :
    rowColumnCheck integerGrams directData pair0076 140 = true :=
  row_decoded_column integerGrams directData pair0076 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0140 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0076 pair0140 1 10 2 9 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0076.permutations
    pair_query0140.permutations (row_hnum_of_cached_queries integerGrams directData pair0076 pair0140 76 140 196 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0076 pair_query0140 holo_map196 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 9 10 128 1 30 32 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0069 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 9 2 10 68 1 1 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 9 1 68 1 12 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0491 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 9 2 1 128 1 22 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0679 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0900 (by decide +kernel) )) scalar030_02)

theorem coefficient_0076_0203 :
    rowColumnCheck integerGrams directData pair0076 203 = true :=
  row_decoded_column integerGrams directData pair0076 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0203 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair0203 1 10 3 8 0 0 0 0 0 pair_query0076.permutations pair_query0203.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair0203 76 203 196 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query0203 holo_map196 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3
    8 10 136 1 20 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0802 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 8 3 10 76 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 8 1 76 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 3 1 136 1 12 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_0273 :
    rowColumnCheck integerGrams directData pair0076 273 = true :=
  row_decoded_column integerGrams directData pair0076 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0273 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0076 pair0273 1 10 4 15 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0076.permutations
    pair_query0273.permutations (row_hnum_of_cached_queries integerGrams directData pair0076 pair0273 76 273 196 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0076
    pair_query0273 holo_map196 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 15 10 12 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0071 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    15 4 10 200 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0082 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 15 1 200 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0674 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    15 4 1 12 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0685 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0076_0334 :
    rowColumnCheck integerGrams directData pair0076 334 = true :=
  row_decoded_column integerGrams directData pair0076 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair0334 1 10 5 14 0 0 0 0 0 pair_query0076.permutations pair_query0334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair0334 76 334 196 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query0334 holo_map196 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    14 10 4 1 1 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 14 5 10 192 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 14 1 192 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 5 1 4 1 22 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0336 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_0394 :
    rowColumnCheck integerGrams directData pair0076 394 = true :=
  row_decoded_column integerGrams directData pair0076 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0394 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair0394 1 10 6 13 0 0 0 0 0 pair_query0076.permutations pair_query0394.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair0394 76 394 196 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query0394 holo_map196 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6
    13 10 132 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 13 6 10 64 1 1 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 13 1 64 1 22 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 6 1 132 2 22 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0403
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_0453 :
    rowColumnCheck integerGrams directData pair0076 453 = true :=
  row_decoded_column integerGrams directData pair0076 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair0453 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076
    pair0453 1 10 7 12 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0076.permutations pair_query0453.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0076 pair0453 76 453 196 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0076 pair_query0453
    holo_map196 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7 12 10 140 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0074 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    12 7 10 72 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 12 1 72 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0677
    ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 7 1 140 2 21 19 28 1 (-1)
    (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0076_1104 :
    rowColumnCheck integerGrams directData pair0076 1104 = true :=
  row_decoded_column integerGrams directData pair0076 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair1104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair1104 1 10 19 21 0 0 0 0 0 pair_query0076.permutations pair_query1104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair1104 76 1104 196 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query1104 holo_map196 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    19 21 10 138 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 21 19 10 78 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0088 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 21 1 78 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0689 ordered_query1408 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 19 1 138 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query1274 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_1419 :
    rowColumnCheck integerGrams directData pair0076 1419 = true :=
  row_decoded_column integerGrams directData pair0076 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair1419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair1419 1 10 26 28 0 0 0 0 0 pair_query0076.permutations pair_query1419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair1419 76 1419 196 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query1419 holo_map196 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    26 28 10 170 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0093 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 28 26 10 110 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0095 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 28 1 110 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0696 ordered_query1877 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 26 1 170 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query1743 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_1685 :
    rowColumnCheck integerGrams directData pair0076 1685 = true :=
  row_decoded_column integerGrams directData pair0076 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair1685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair1685 1 10 33 35 0 0 0 0 0 pair_query0076.permutations pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair1685 76 1685 196 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    33 35 10 168 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0100 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 35 33 10 108 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0102 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 33 35 1 108 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0703 ordered_query2346 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 33 1 168 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query2212
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_1902 :
    rowColumnCheck integerGrams directData pair0076 1902 = true :=
  row_decoded_column integerGrams directData pair0076 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair1902 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair1902 1 10 40 42 0 0 0 0 0 pair_query0076.permutations pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair1902 76 1902 196 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    40 42 10 137 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 42 40 10 77 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 42 1 77 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0710 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 40 1 137 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query2681 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_2127 :
    rowColumnCheck integerGrams directData pair0076 2127 = true :=
  row_decoded_column integerGrams directData pair0076 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair2127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair2127 1 10 50 52 0 0 0 0 0 pair_query0076.permutations pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair2127 76 2127 196 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    50 52 10 153 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 52 50 10 93 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 52 1 93 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0720 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 50 1 153 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query3351 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0076_2252 :
    rowColumnCheck integerGrams directData pair0076 2252 = true :=
  row_decoded_column integerGrams directData pair0076 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0076 pair2252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0076 pair2252 1 10 60 62 0 0 0 0 0 pair_query0076.permutations pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0076 pair2252 76 2252 196 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0076 pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    60 62 10 152 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 62 60 10 92 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 60 62 1 92 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0730 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 60 1 152 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query4021
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_0010 :
    rowColumnCheck integerGrams directData pair0077 10 = true :=
  row_decoded_column integerGrams directData pair0077 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair0010 1 11 0 10 0 0 0 0 0 pair_query0077.permutations pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair0010 77 10 204 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    10 11 8 1 10 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 10 0 11 196 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 10 1 196 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0737 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 0 1 8 1 32 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_0077 :
    rowColumnCheck integerGrams directData pair0077 77 = true :=
  row_decoded_column integerGrams directData pair0077 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0077 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0077 pair0077 1 11 1 11 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0077.permutations
    pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData pair0077 pair0077 77 77 204 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0077
    pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 11 11 0 0 1 11 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0078 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 11 1 11 204 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0078 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 11 1 204 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0738 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    11 1 1 0 0 11 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0748 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0738 (by decide +kernel) )) scalar047_03)

theorem coefficient_0077_0139 :
    rowColumnCheck integerGrams directData pair0077 139 = true :=
  row_decoded_column integerGrams directData pair0077 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair0139 1 11 2 8 0 0 0 0 0 pair_query0077.permutations pair_query0139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair0139 77 139 204 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query0139 holo_map204 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2
    8 11 128 1 30 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1202 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 8 2 11 76 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 8 1 76 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 2 1 128 1 12 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_0204 :
    rowColumnCheck integerGrams directData pair0077 204 = true :=
  row_decoded_column integerGrams directData pair0077 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0204 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0077 pair0204 1 11 3 9 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0077.permutations
    pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData pair0077 pair0204 77 204 204 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0077 pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 9 11 136 1 20 22 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0070 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0822 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 9 3 11 68 1 1 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 9 1 68 1 13 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0740 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 9 3 1 136 1 32 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0746 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1310 (by decide +kernel) )) scalar030_02)

theorem coefficient_0077_0272 :
    rowColumnCheck integerGrams directData pair0077 272 = true :=
  row_decoded_column integerGrams directData pair0077 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0272 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077
    pair0272 1 11 4 14 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0077.permutations pair_query0272.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0077 pair0272 77 272 204 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0077 pair_query0272
    holo_map204 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 14 11 12 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0071 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 14 4 11 192 2 9 24 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 14 1 192 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0939
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 4 1 12 2 23 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_01)

theorem coefficient_0077_0335 :
    rowColumnCheck integerGrams directData pair0077 335 = true :=
  row_decoded_column integerGrams directData pair0077 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair0335 1 11 5 15 0 0 0 0 0 pair_query0077.permutations pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair0335 77 335 204 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    15 11 4 1 1 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 15 5 11 200 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 15 1 200 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0742 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 5 1 4 1 23 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0336 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_0393 :
    rowColumnCheck integerGrams directData pair0077 393 = true :=
  row_decoded_column integerGrams directData pair0077 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0393 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0077 pair0393 1 11 6 12 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0077.permutations
    pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData pair0077 pair0393 77 393 204 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0077
    pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6 12 11 132 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0073 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    12 6 11 72 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0079 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 12 1 72 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0743
    ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 6 1 132 2 21 18 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0749 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0077_0454 :
    rowColumnCheck integerGrams directData pair0077 454 = true :=
  row_decoded_column integerGrams directData pair0077 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair0454 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair0454 1 11 7 13 0 0 0 0 0 pair_query0077.permutations pair_query0454.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair0454 77 454 204 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query0454 holo_map204 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7
    13 11 140 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 13 7 11 64 1 1 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 13 1 64 1 23 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 7 1 140 2 23 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0470
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_1056 :
    rowColumnCheck integerGrams directData pair0077 1056 = true :=
  row_decoded_column integerGrams directData pair0077 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair1056 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair1056 1 11 18 21 0 0 0 0 0 pair_query0077.permutations pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair1056 77 1056 204 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    18 21 11 130 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 21 18 11 78 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0088 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 21 1 78 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0755 ordered_query1408 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 18 1 130 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query1207 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_1378 :
    rowColumnCheck integerGrams directData pair0077 1378 = true :=
  row_decoded_column integerGrams directData pair0077 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair1378 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair1378 1 11 25 28 0 0 0 0 0 pair_query0077.permutations pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair1378 77 1378 204 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    25 28 11 162 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 28 25 11 110 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0095 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 28 1 110 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0762 ordered_query1877 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 25 1 162 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query1676 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_1651 :
    rowColumnCheck integerGrams directData pair0077 1651 = true :=
  row_decoded_column integerGrams directData pair0077 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair1651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair1651 1 11 32 35 0 0 0 0 0 pair_query0077.permutations pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair1651 77 1651 204 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    32 35 11 160 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 35 32 11 108 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0102 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 35 1 108 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0769 ordered_query2346 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 32 1 160 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query2145
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_1875 :
    rowColumnCheck integerGrams directData pair0077 1875 = true :=
  row_decoded_column integerGrams directData pair0077 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair1875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair1875 1 11 39 42 0 0 0 0 0 pair_query0077.permutations pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair1875 77 1875 204 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    39 42 11 129 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 42 39 11 77 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 42 1 77 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0776 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 39 1 129 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0779 ordered_query2614 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_2110 :
    rowColumnCheck integerGrams directData pair0077 2110 = true :=
  row_decoded_column integerGrams directData pair0077 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair2110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair2110 1 11 49 52 0 0 0 0 0 pair_query0077.permutations pair_query2110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair2110 77 2110 204 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query2110 holo_map204 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    49 52 11 145 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 52 49 11 93 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 52 1 93 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0786 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 49 1 145 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0789 ordered_query3284 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0077_2245 :
    rowColumnCheck integerGrams directData pair0077 2245 = true :=
  row_decoded_column integerGrams directData pair0077 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0077 pair2245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0077 pair2245 1 11 59 62 0 0 0 0 0 pair_query0077.permutations pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0077 pair2245 77 2245 204 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0077 pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    59 62 11 144 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 62 59 11 92 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query3964 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 62 1 92 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0796 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 59 1 144 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0799 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
