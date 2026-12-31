/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch001.coefficient_0200_0627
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0200_0627 :
    rowColumnCheck integerGrams directData pair0200 627 = true :=
  row_decoded_column integerGrams directData pair0200 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair0627 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0200 pair0627 3 5 10 12 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0200.permutations
    pair_query0627.permutations (row_hnum_of_cached_queries integerGrams directData pair0200 pair0627 200 627 140 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0200
    pair_query0627 holo_map140 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10 12 5 76 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0211 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    12 10 5 192 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0213 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 12 3 192 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0345
    ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 10 3 76 2 21 18 28 (-1) 1
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0347 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0200_0684 :
    rowColumnCheck integerGrams directData pair0200 684 = true :=
  row_decoded_column integerGrams directData pair0200 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair0684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair0684 3 5 11 13 0 0 0 0 0 pair_query0200.permutations pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair0684 200 684 140 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    3 11 13 5 68 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 13 11 5 200 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 13 3 200 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 11 3 68 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )) scalar065_10)

theorem coefficient_0200_1055 :
    rowColumnCheck integerGrams directData pair0200 1055 = true :=
  row_decoded_column integerGrams directData pair0200 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair1055 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair1055 3 5 18 20 0 0 0 0 0 pair_query0200.permutations pair_query1055.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair1055 200 1055 140 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query1055 holo_map140 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 20 5 10 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 20 18 5 134 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 20 3 134 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0353 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 18 3 10 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0200_1377 :
    rowColumnCheck integerGrams directData pair0200 1377 = true :=
  row_decoded_column integerGrams directData pair0200 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair1377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair1377 3 5 25 27 0 0 0 0 0 pair_query0200.permutations pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair1377 200 1377 140 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 27 5 42 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 25 5 166 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 27 3 166 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0360 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 25 3 42 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0200_1650 :
    rowColumnCheck integerGrams directData pair0200 1650 = true :=
  row_decoded_column integerGrams directData pair0200 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair1650 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair1650 3 5 32 34 0 0 0 0 0 pair_query0200.permutations pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair1650 200 1650 140 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 34 5 40 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 32 5 164 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 34 3 164 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0367 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 32 3 40 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0200_1874 :
    rowColumnCheck integerGrams directData pair0200 1874 = true :=
  row_decoded_column integerGrams directData pair0200 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair1874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair1874 3 5 39 41 0 0 0 0 0 pair_query0200.permutations pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair1874 200 1874 140 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 41 5 9 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 41 39 5 133 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 41 3 133 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0374 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 39 3 9 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query2616 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0200_2109 :
    rowColumnCheck integerGrams directData pair0200 2109 = true :=
  row_decoded_column integerGrams directData pair0200 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair2109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair2109 3 5 49 51 0 0 0 0 0 pair_query0200.permutations pair_query2109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair2109 200 2109 140 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query2109 holo_map140 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 51 5 25 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 49 5 149 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 51 3 149 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0384 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 49 3 25 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query3286 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0200_2244 :
    rowColumnCheck integerGrams directData pair0200 2244 = true :=
  row_decoded_column integerGrams directData pair0200 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair2244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0200 pair2244 3 5 59 61 0 0 0 0 0 pair_query0200.permutations pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0200 pair2244 200 2244 140 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0200 pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 61 5 24 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 59 5 148 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 59 61 3 148 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0394 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 59 3 24 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0396 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_0005 :
    rowColumnCheck integerGrams directData pair0201 5 = true :=
  row_decoded_column integerGrams directData pair0201 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair0005 3 6 0 5 0 0 0 0 0 pair_query0201.permutations pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair0005 201 5 12 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 5 6
    128 1 10 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0431 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 5 0 6 140 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 0 5 3 140 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0402 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 0 3 128 1 21 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_0070 :
    rowColumnCheck integerGrams directData pair0201 70 = true :=
  row_decoded_column integerGrams directData pair0201 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair0070 3 6 1 4 0 0 0 0 0 pair_query0201.permutations pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair0070 201 70 12 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 4 6
    136 1 30 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1201 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 4 1 6 132 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0205 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 1 4 3 132 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 1 3 136 1 11 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0460 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_0138 :
    rowColumnCheck integerGrams directData pair0201 138 = true :=
  row_decoded_column integerGrams directData pair0201 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0138 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0201 pair0138 3 6 2 7 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0201.permutations
    pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData pair0201 pair0138 201 138 12 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0201
    pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 7 6 8 1 30 31 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    7 2 6 4 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 7 3 4 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0404
    ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 2 3 8 1 21 20 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0409 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0860
    (by decide +kernel) )) scalar030_02)

theorem coefficient_0201_0201 :
    rowColumnCheck integerGrams directData pair0201 201 = true :=
  row_decoded_column integerGrams directData pair0201 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0201 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0201 pair0201 3 6 3 6 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0201.permutations
    pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData pair0201 pair0201 201 201 12 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0201
    pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 6 6 0 0 3 6 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0207 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 6 3 6 12 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0207 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 6 3 12 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0405 ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    6 3 3 0 0 6 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0408 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0405 (by decide +kernel) )) scalar047_03)

theorem coefficient_0201_0513 :
    rowColumnCheck integerGrams directData pair0201 513 = true :=
  row_decoded_column integerGrams directData pair0201 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0513 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0201 pair0513 3 6 8 13 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0201.permutations
    pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData pair0201 pair0513 201 513 12 2 9 10 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0201
    pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 13 6 196 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0209 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    13 8 6 200 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0214 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 13 3 200 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0410 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    13 8 3 196 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0415 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0201_0570 :
    rowColumnCheck integerGrams directData pair0201 570 = true :=
  row_decoded_column integerGrams directData pair0201 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0570 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201
    pair0570 3 6 9 12 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0201.permutations pair_query0570.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0201 pair0570 201 570 12 2 9 11 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0201 pair_query0570 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 12 6 204 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0210 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 9 6 192 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 12 3 192 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0807 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 9 3 204 2 21 18 28 (-1) (-1) 34242231940427512342629963675
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_01)

theorem coefficient_0201_0630 :
    rowColumnCheck integerGrams directData pair0201 630 = true :=
  row_decoded_column integerGrams directData pair0201 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0630 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair0630 3 6 10 15 0 0 0 0 0 pair_query0201.permutations pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair0630 201 630 12 2 9 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    15 6 76 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 15 10 6 64 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 15 3 64 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 10 3 76 2 22 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_0685 :
    rowColumnCheck integerGrams directData pair0201 685 = true :=
  row_decoded_column integerGrams directData pair0201 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair0685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair0685 3 6 11 14 0 0 0 0 0 pair_query0201.permutations pair_query0685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair0685 201 685 12 2 9 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query0685 holo_map012 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    14 6 68 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 14 11 6 72 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 14 3 72 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 11 3 68 1 22 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_1006 :
    rowColumnCheck integerGrams directData pair0201 1006 = true :=
  row_decoded_column integerGrams directData pair0201 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair1006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair1006 3 6 17 20 0 0 0 0 0 pair_query0201.permutations pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair1006 201 1006 12 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17
    20 6 138 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 20 17 6 134 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 20 3 134 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0419 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 17 3 138 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0422 ordered_query1142 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_1335 :
    rowColumnCheck integerGrams directData pair0201 1335 = true :=
  row_decoded_column integerGrams directData pair0201 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair1335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair1335 3 6 24 27 0 0 0 0 0 pair_query0201.permutations pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair1335 201 1335 12 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24
    27 6 170 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 24 6 166 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 24 27 3 166 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0426 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 24 3 170 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0429 ordered_query1611 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_1615 :
    rowColumnCheck integerGrams directData pair0201 1615 = true :=
  row_decoded_column integerGrams directData pair0201 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair1615 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair1615 3 6 31 34 0 0 0 0 0 pair_query0201.permutations pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair1615 201 1615 12 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31
    34 6 168 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 31 6 164 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 31 34 3 164 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0433 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 31 3 168 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0436 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_1846 :
    rowColumnCheck integerGrams directData pair0201 1846 = true :=
  row_decoded_column integerGrams directData pair0201 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair1846 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair1846 3 6 38 41 0 0 0 0 0 pair_query0201.permutations pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair1846 201 1846 12 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38
    41 6 137 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 41 38 6 133 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 41 3 133 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0440 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 38 3 137 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0443 ordered_query2549 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_2091 :
    rowColumnCheck integerGrams directData pair0201 2091 = true :=
  row_decoded_column integerGrams directData pair0201 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair2091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair2091 3 6 48 51 0 0 0 0 0 pair_query0201.permutations pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair2091 201 2091 12 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    51 6 153 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 48 6 149 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 51 3 149 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0450 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 48 3 153 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0453 ordered_query3219 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0201_2236 :
    rowColumnCheck integerGrams directData pair0201 2236 = true :=
  row_decoded_column integerGrams directData pair0201 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0201 pair2236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0201 pair2236 3 6 58 61 0 0 0 0 0 pair_query0201.permutations pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0201 pair2236 201 2236 12 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0201 pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58
    61 6 152 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 58 6 148 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 61 3 148 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0460 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 58 3 152 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0463 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_0004 :
    rowColumnCheck integerGrams directData pair0202 4 = true :=
  row_decoded_column integerGrams directData pair0202 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0004 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0202 pair0004 3 7 0 4 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0202.permutations
    pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData pair0202 pair0004 202 4 4 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0202
    pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 4 7 128 1 10 1 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0401 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    4 0 7 132 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0205 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 4 3 132 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0469
    ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 0 3 128 1 11 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0473 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0440
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0202_0071 :
    rowColumnCheck integerGrams directData pair0202 71 = true :=
  row_decoded_column integerGrams directData pair0202 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0071 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0202 pair0071 3 7 1 5 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0202.permutations
    pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData pair0202 pair0071 202 71 4 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0202
    pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 5 7 136 1 30 21 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 5 1 7 140 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0206 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 5 3 140 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0470 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 5 1 3 136 1 31 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0474 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1260 (by decide +kernel) )) scalar057_01)

theorem coefficient_0202_0137 :
    rowColumnCheck integerGrams directData pair0202 137 = true :=
  row_decoded_column integerGrams directData pair0202 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0137 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0202 pair0137 3 7 2 6 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0202.permutations
    pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData pair0202 pair0137 202 137 4 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0202
    pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 6 7 8 1 30 21 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    6 2 7 12 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0207 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2 6 3 12 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0471
    ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 2 3 8 1 31 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0475 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1260
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0202_0202 :
    rowColumnCheck integerGrams directData pair0202 202 = true :=
  row_decoded_column integerGrams directData pair0202 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0202 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0202 pair0202 3 7 3 7 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0202.permutations
    pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData pair0202 pair0202 202 202 4 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0202
    pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 7 7 0 0 3 7 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0208 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 7 3 7 4 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 7 3 4 1 13 13 40 1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
    ordered_query0472 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 3 3 0 0 7 3 67 1 1
    (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0476 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0472 (by decide +kernel) )) scalar057_06)

theorem coefficient_0202_0512 :
    rowColumnCheck integerGrams directData pair0202 512 = true :=
  row_decoded_column integerGrams directData pair0202 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0512 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair0512 3 7 8 12 0 0 0 0 0 pair_query0202.permutations pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair0512 202 512 4 1 3 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 12
    7 196 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 12 8 7 192 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 12 3 192 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 8 3 196 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0539 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_0571 :
    rowColumnCheck integerGrams directData pair0202 571 = true :=
  row_decoded_column integerGrams directData pair0202 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0571 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair0571 3 7 9 13 0 0 0 0 0 pair_query0202.permutations pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair0571 202 571 4 1 3 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 13
    7 204 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 13 9 7 200 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 13 3 200 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0478 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 9 3 204 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_0629 :
    rowColumnCheck integerGrams directData pair0202 629 = true :=
  row_decoded_column integerGrams directData pair0202 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0629 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair0629 3 7 10 14 0 0 0 0 0 pair_query0202.permutations pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair0629 202 629 4 1 3 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10 14
    7 76 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 14 10 7 72 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 14 3 72 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0479 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 10 3 76 2 23 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_0686 :
    rowColumnCheck integerGrams directData pair0202 686 = true :=
  row_decoded_column integerGrams directData pair0202 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair0686 3 7 11 15 0 0 0 0 0 pair_query0202.permutations pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair0686 202 686 4 1 3 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 15
    7 68 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 15 11 7 64 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 15 3 64 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 11 3 68 1 23 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_0956 :
    rowColumnCheck integerGrams directData pair0202 956 = true :=
  row_decoded_column integerGrams directData pair0202 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair0956 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202
    pair0956 3 7 16 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0202.permutations pair_query0956.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0202 pair0956 202 956 4 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0202 pair_query0956 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 20 7 130 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 20 16 7 134 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 16 20 3 134 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1343 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 16 3 130 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0489 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0202_1198 :
    rowColumnCheck integerGrams directData pair0202 1198 = true :=
  row_decoded_column integerGrams directData pair0202 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1198 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair1198 3 7 21 22 0 0 0 0 0 pair_query0202.permutations pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair1198 202 1198 4 1 3 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 21
    22 7 198 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 22 21 7 194 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 22 3 194 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0490 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 21 3 198 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0491 ordered_query1410 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_1292 :
    rowColumnCheck integerGrams directData pair0202 1292 = true :=
  row_decoded_column integerGrams directData pair0202 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202
    pair1292 3 7 23 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0202.permutations pair_query1292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0202 pair1292 202 1292 4 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1292 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 27 7 162 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 27 23 7 166 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 23 27 3 166 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1812 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 23 3 162 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0202_1499 :
    rowColumnCheck integerGrams directData pair0202 1499 = true :=
  row_decoded_column integerGrams directData pair0202 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair1499 3 7 28 29 0 0 0 0 0 pair_query0202.permutations pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair1499 202 1499 4 1 3 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 28
    29 7 230 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 28 7 226 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 28 29 3 226 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0497 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 28 3 230 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0498 ordered_query1879 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_1579 :
    rowColumnCheck integerGrams directData pair0202 1579 = true :=
  row_decoded_column integerGrams directData pair0202 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1579 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202
    pair1579 3 7 30 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0202.permutations pair_query1579.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0202 pair1579 202 1579 4 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1579 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 34 7 160 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 34
    30 7 164 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0235 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 30 34 3 164 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0499
    ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 30 3 160 2 2 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0503 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0202_1751 :
    rowColumnCheck integerGrams directData pair0202 1751 = true :=
  row_decoded_column integerGrams directData pair0202 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair1751 3 7 35 36 0 0 0 0 0 pair_query0202.permutations pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair1751 202 1751 4 1 3 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 35
    36 7 228 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 35 7 224 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 35 36 3 224 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0504 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 36 35 3 228 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0505 ordered_query2348 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_1817 :
    rowColumnCheck integerGrams directData pair0202 1817 = true :=
  row_decoded_column integerGrams directData pair0202 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1817 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202
    pair1817 3 7 37 41 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0202.permutations pair_query1817.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0202 pair1817 202 1817 4 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1817 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 41 7 129 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 41 37 7 133 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0242 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 37 41 3 133 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0506 ordered_query2750 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 37 3 129 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0510 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0202_1954 :
    rowColumnCheck integerGrams directData pair0202 1954 = true :=
  row_decoded_column integerGrams directData pair0202 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair1954 3 7 42 43 0 0 0 0 0 pair_query0202.permutations pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair1954 202 1954 4 1 3 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 42
    43 7 197 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 43 42 7 193 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 42 43 3 193 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0511 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 42 3 197 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0512 ordered_query2817 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_2072 :
    rowColumnCheck integerGrams directData pair0202 2072 = true :=
  row_decoded_column integerGrams directData pair0202 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2072 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202
    pair2072 3 7 47 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0202.permutations pair_query2072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0202 pair2072 202 2072 4 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2072 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 51 7 145 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 51 47 7 149 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0252 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 47 51 3 149 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0516 ordered_query3420 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 47 3 145 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0520 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0202_2159 :
    rowColumnCheck integerGrams directData pair0202 2159 = true :=
  row_decoded_column integerGrams directData pair0202 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair2159 3 7 52 53 0 0 0 0 0 pair_query0202.permutations pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair2159 202 2159 4 1 3 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 52
    53 7 213 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 52 7 209 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 52 53 3 209 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0521 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 53 52 3 213 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0522 ordered_query3487 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0202_2227 :
    rowColumnCheck integerGrams directData pair0202 2227 = true :=
  row_decoded_column integerGrams directData pair0202 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2227 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202
    pair2227 3 7 57 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0202.permutations pair_query2227.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0202 pair2227 202 2227 4 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2227 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 61 7 144 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0258 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 61
    57 7 148 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0262 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 57 61 3 148 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0526
    ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 57 3 144 2 2 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0530 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0202_2264 :
    rowColumnCheck integerGrams directData pair0202 2264 = true :=
  row_decoded_column integerGrams directData pair0202 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0202 pair2264 3 7 62 63 0 0 0 0 0 pair_query0202.permutations pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0202 pair2264 202 2264 4 1 3 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 62
    63 7 212 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 62 7 208 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 62 63 3 208 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0531 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 63 62 3 212 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0532 ordered_query4157 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0203_0011 :
    rowColumnCheck integerGrams directData pair0203 11 = true :=
  row_decoded_column integerGrams directData pair0203 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0011 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0203 pair0011 3 8 0 11 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0203.permutations
    pair_query0011.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair0011 203 11 196 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query0011 holo_map196 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 11 8 128 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    11 0 8 68 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0212 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 11 3 68 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0536
    ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 0 3 128 1 2 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0547 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0080
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0203_0076 :
    rowColumnCheck integerGrams directData pair0203 76 = true :=
  row_decoded_column integerGrams directData pair0203 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0203 pair0076 3 8 1 10 0 0 0 0 0 pair_query0203.permutations pair_query0076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0203 pair0076 203 76 196 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0076 holo_map196 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    10 8 136 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 10 1 8 76 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 10 3 76 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 1 3 136 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) )) scalar065_10)

theorem coefficient_0203_0140 :
    rowColumnCheck integerGrams directData pair0203 140 = true :=
  row_decoded_column integerGrams directData pair0203 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0140 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0203 pair0140 3 8 2 9 0 0 0 0 0 pair_query0203.permutations pair_query0140.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0203 pair0140 203 140 196 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0140 holo_map196 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    9 8 8 1 30 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 9 2 8 204 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 2 9 3 204 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 2 3 8 1 2 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) )) scalar065_10)

theorem coefficient_0203_0203 :
    rowColumnCheck integerGrams directData pair0203 203 = true :=
  row_decoded_column integerGrams directData pair0203 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0203 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0203
    pair0203 3 8 3 8 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0203.permutations pair_query0203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0203 pair0203 203 203 196 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0203 holo_map196 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 8 8 0 0 3 8 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 3 8 196 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 8 3 196 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0539 ordered_query0539 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 3 3 0 0 8 3 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0539 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0203_0273 :
    rowColumnCheck integerGrams directData pair0203 273 = true :=
  row_decoded_column integerGrams directData pair0203 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0203 pair0273 3 8 4 15 0 0 0 0 0 pair_query0203.permutations pair_query0273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0203 pair0273 203 273 196 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0273 holo_map196 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    4 15 8 132 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0205 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 15 4 8 64 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 15 3 64 1 20 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15 4 3 132 2 20 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query0271 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0203_0334 :
    rowColumnCheck integerGrams directData pair0203 334 = true :=
  row_decoded_column integerGrams directData pair0203 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0334 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0203
    pair0334 3 8 5 14 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0203.permutations pair_query0334.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0203 pair0334 203 334 196 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0334 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 14 8 140 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0206 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14 5 8 72 2 9 25 28 1 (-1)
    (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 14 3 72 2 20 18 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0541 ordered_query0941
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14 5 3 140 2 20 18 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_00)

theorem coefficient_0203_0394 :
    rowColumnCheck integerGrams directData pair0203 394 = true :=
  row_decoded_column integerGrams directData pair0203 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0394 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0203 pair0394 3 8 6 13 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0203.permutations
    pair_query0394.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair0394 203 394 196 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query0394 holo_map196 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6 13 8 12 2 9 25 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0207 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    13 6 8 200 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0214 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 13 3 200 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0542 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    13 6 3 12 2 20 18 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0549 ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0203_0453 :
    rowColumnCheck integerGrams directData pair0203 453 = true :=
  row_decoded_column integerGrams directData pair0203 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0453 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0203 pair0453 3 8 7 12 0 0 0 0 0 pair_query0203.permutations pair_query0453.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0203 pair0453 203 453 196 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0453 holo_map196 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    7 12 8 4 1 3 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 12 7 8 192 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 12 3 192 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 7 3 4 1 20 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )) scalar065_10)

theorem coefficient_0203_1104 :
    rowColumnCheck integerGrams directData pair0203 1104 = true :=
  row_decoded_column integerGrams directData pair0203 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1104 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0203 pair1104 3 8 19 21 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0203.permutations
    pair_query1104.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair1104 203 1104 196 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query1104 holo_map196 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 21 8 2 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0220 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 21 19 8 198 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0222 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 19 21 3 198 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0555 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 19 3 2 1 5 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0213 (by decide +kernel) )) scalar063_03)

theorem coefficient_0203_1419 :
    rowColumnCheck integerGrams directData pair0203 1419 = true :=
  row_decoded_column integerGrams directData pair0203 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1419 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0203 pair1419 3 8 26 28 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0203.permutations
    pair_query1419.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair1419 203 1419 196 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query1419 holo_map196 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 28 8 34 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0227 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 28 26 8 230 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0229 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 26 28 3 230 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0562 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 26 3 34 1 5 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0213 (by decide +kernel) )) scalar063_03)

theorem coefficient_0203_1685 :
    rowColumnCheck integerGrams directData pair0203 1685 = true :=
  row_decoded_column integerGrams directData pair0203 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1685 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0203 pair1685 3 8 33 35 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0203.permutations
    pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair1685 203 1685 196 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 35 8 32 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0234 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 35 33 8 228 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0236 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 33 35 3 228 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0569 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 33 3 32 1 5 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0571 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0213 (by decide +kernel) )) scalar063_03)

theorem coefficient_0203_1902 :
    rowColumnCheck integerGrams directData pair0203 1902 = true :=
  row_decoded_column integerGrams directData pair0203 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1902 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0203 pair1902 3 8 40 42 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0203.permutations
    pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair1902 203 1902 196 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 42 8 1 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0241 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 42 40 8 197 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0243 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 40 42 3 197 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0576 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 40 3 1 1 5 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0578 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0213 (by decide +kernel) )) scalar063_03)

theorem coefficient_0203_2127 :
    rowColumnCheck integerGrams directData pair0203 2127 = true :=
  row_decoded_column integerGrams directData pair0203 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair2127 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0203 pair2127 3 8 50 52 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0203.permutations
    pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair2127 203 2127 196 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 52 8 17 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0251 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 52 50 8 213 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0253 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 50 52 3 213 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0586 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    52 50 3 17 1 5 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0588 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0213 (by decide +kernel) )) scalar063_03)

theorem coefficient_0203_2252 :
    rowColumnCheck integerGrams directData pair0203 2252 = true :=
  row_decoded_column integerGrams directData pair0203 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair2252 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0203 pair2252 3 8 60 62 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0203.permutations
    pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData pair0203 pair2252 203 2252 196 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0203
    pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 62 8 16 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0261 ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 62 60 8 212 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0263 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 60 62 3 212 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0596 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    62 60 3 16 1 5 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0598 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0213 (by decide +kernel) )) scalar063_03)

theorem coefficient_0204_0010 :
    rowColumnCheck integerGrams directData pair0204 10 = true :=
  row_decoded_column integerGrams directData pair0204 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair0010 3 9 0 10 0 0 0 0 0 pair_query0204.permutations pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair0010 204 10 204 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    10 9 128 1 10 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 10 0 9 76 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 10 3 76 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0603 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 0 3 128 1 32 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_0077 :
    rowColumnCheck integerGrams directData pair0204 77 = true :=
  row_decoded_column integerGrams directData pair0204 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0077 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0204 pair0077 3 9 1 11 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0204.permutations
    pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData pair0204 pair0077 204 77 204 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0204 pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 11 9 136 1 30 32 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 11 1 9 68 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 11 3 68 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 11 1 3 136 1 22 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0614 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0900 (by decide +kernel) )) scalar030_02)

theorem coefficient_0204_0139 :
    rowColumnCheck integerGrams directData pair0204 139 = true :=
  row_decoded_column integerGrams directData pair0204 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair0139 3 9 2 8 0 0 0 0 0 pair_query0204.permutations pair_query0139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair0139 204 139 204 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query0139 holo_map204 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    8 9 8 1 30 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1202 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 8 2 9 196 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 2 8 3 196 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 2 3 8 1 12 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_0204 :
    rowColumnCheck integerGrams directData pair0204 204 = true :=
  row_decoded_column integerGrams directData pair0204 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0204 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0204 pair0204 3 9 3 9 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0204.permutations
    pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData pair0204 pair0204 204 204 204 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0204
    pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 9 9 0 0 3 9 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0210 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 9 3 9 204 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 9 3 204 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0606 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    9 3 3 0 0 9 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0612 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0606 (by decide +kernel) )) scalar047_03)

theorem coefficient_0204_0272 :
    rowColumnCheck integerGrams directData pair0204 272 = true :=
  row_decoded_column integerGrams directData pair0204 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0272 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0204 pair0272 3 9 4 14 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0204.permutations
    pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData pair0204 pair0272 204 272 204 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0204
    pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 14 9 132 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0205 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 4 9 72 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0215 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 14 3 72 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0607
    ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 4 3 132 2 23 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0617 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0204_0335 :
    rowColumnCheck integerGrams directData pair0204 335 = true :=
  row_decoded_column integerGrams directData pair0204 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair0335 3 9 5 15 0 0 0 0 0 pair_query0204.permutations pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair0335 204 335 204 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    5 15 9 140 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 15 5 9 64 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 15 3 64 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 5 3 140 2 22 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0338
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_0393 :
    rowColumnCheck integerGrams directData pair0204 393 = true :=
  row_decoded_column integerGrams directData pair0204 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0393 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204
    pair0393 3 9 6 12 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0204.permutations pair_query0393.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0204 pair0393 204 393 204 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0204 pair_query0393
    holo_map204 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6 12 9 12 2 9 24 28 1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0207 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 6 9 192 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 12 3 192 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0807 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12 6 3 12 2 21 18 28 1 1 34242231940427512342629963675
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0615 ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_01)

theorem coefficient_0204_0454 :
    rowColumnCheck integerGrams directData pair0204 454 = true :=
  row_decoded_column integerGrams directData pair0204 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair0454 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair0454 3 9 7 13 0 0 0 0 0 pair_query0204.permutations pair_query0454.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair0454 204 454 204 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query0454 holo_map204 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    7 13 9 4 1 3 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 13 7 9 200 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 13 3 200 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0610 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 7 3 4 1 21 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_1056 :
    rowColumnCheck integerGrams directData pair0204 1056 = true :=
  row_decoded_column integerGrams directData pair0204 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair1056 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair1056 3 9 18 21 0 0 0 0 0 pair_query0204.permutations pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair1056 204 1056 204 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 21 9 10 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 21 18 9 198 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 18 21 3 198 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0621 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 18 3 10 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0624 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_1378 :
    rowColumnCheck integerGrams directData pair0204 1378 = true :=
  row_decoded_column integerGrams directData pair0204 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair1378 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair1378 3 9 25 28 0 0 0 0 0 pair_query0204.permutations pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair1378 204 1378 204 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 28 9 42 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 25 9 230 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1684 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 25 28 3 230 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0628 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 25 3 42 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0631 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_1651 :
    rowColumnCheck integerGrams directData pair0204 1651 = true :=
  row_decoded_column integerGrams directData pair0204 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair1651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair1651 3 9 32 35 0 0 0 0 0 pair_query0204.permutations pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair1651 204 1651 204 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 35 9 40 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 32 9 228 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query2153 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 32 35 3 228 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0635 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 32 3 40 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0638 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_1875 :
    rowColumnCheck integerGrams directData pair0204 1875 = true :=
  row_decoded_column integerGrams directData pair0204 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair1875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair1875 3 9 39 42 0 0 0 0 0 pair_query0204.permutations pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair1875 204 1875 204 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 42 9 9 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 42 39 9 197 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 42 3 197 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0642 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 39 3 9 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0645 ordered_query2616 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_2110 :
    rowColumnCheck integerGrams directData pair0204 2110 = true :=
  row_decoded_column integerGrams directData pair0204 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair2110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair2110 3 9 49 52 0 0 0 0 0 pair_query0204.permutations pair_query2110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair2110 204 2110 204 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query2110 holo_map204 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 52 9 25 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 49 9 213 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 52 3 213 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0652 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 49 3 25 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0655 ordered_query3286 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0204_2245 :
    rowColumnCheck integerGrams directData pair0204 2245 = true :=
  row_decoded_column integerGrams directData pair0204 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0204 pair2245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0204 pair2245 3 9 59 62 0 0 0 0 0 pair_query0204.permutations pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0204 pair2245 204 2245 204 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0204 pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 62 9 24 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 59 9 212 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 62 3 212 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0662 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 59 3 24 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0665 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_0009 :
    rowColumnCheck integerGrams directData pair0205 9 = true :=
  row_decoded_column integerGrams directData pair0205 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair0009 3 10 0 9 0 0 0 0 0 pair_query0205.permutations pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair0009 205 9 76 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 9 10
    128 1 10 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0432 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 9 0 10 204 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 0 9 3 204 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0670 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 0 3 128 1 22 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0880 (by decide +kernel) )) scalar065_10)

theorem coefficient_0205_0074 :
    rowColumnCheck integerGrams directData pair0205 74 = true :=
  row_decoded_column integerGrams directData pair0205 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0205 pair0074 3 10 1 8 0 0 0 0 0 pair_query0205.permutations pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0205 pair0074 205 74 76 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 8 10
    136 1 30 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1202 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 8 1 10 196 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 1 8 3 196 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 1 3 136 1 12 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
