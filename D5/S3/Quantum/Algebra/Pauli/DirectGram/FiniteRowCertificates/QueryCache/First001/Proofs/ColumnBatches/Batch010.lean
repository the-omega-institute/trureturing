/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch010.coefficient_0115_1836
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0115_1836 :
    rowColumnCheck integerGrams directData pair0115 1836 = true :=
  row_decoded_column integerGrams directData pair0115 pair1836 1836 pair_query1836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair1836 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0115 pair1836 1 49 37 60 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0115.permutations
    pair_query1836.permutations (row_hnum_of_cached_queries integerGrams directData pair0115 pair1836 115 1836 145 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0115
    pair_query1836 holo_map145 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 60 49 9 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0104 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    60 37 49 152 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0127 ordered_query2528 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 60 1 152 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3320 ordered_query4021 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 60 37 1 9 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3343 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0115_1864 :
    rowColumnCheck integerGrams directData pair0115 1864 = true :=
  row_decoded_column integerGrams directData pair0115 pair1864 1864 pair_query1864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair1864 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0115 pair1864 1 49 38 59 0 0 0 0 0 pair_query0115.permutations pair_query1864.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0115 pair1864 115 1864 145 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0115 pair_query1864 holo_map145 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    38 59 49 1 1 1 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 59 38 49 144 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 59 1 144 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3321 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 38 1 1 1 22 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) )) scalar065_10)

theorem coefficient_0115_1891 :
    rowColumnCheck integerGrams directData pair0115 1891 = true :=
  row_decoded_column integerGrams directData pair0115 pair1891 1891 pair_query1891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair1891 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0115 pair1891 1 49 39 58 0 0 0 0 0 pair_query0115.permutations pair_query1891.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0115 pair1891 115 1891 145 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0115 pair_query1891 holo_map145 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    39 58 49 129 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 58 39 49 16 1 1 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 58 1 16 1 22 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3322 ordered_query3887
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 39 1 129 2 22 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3341 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0115_1917 :
    rowColumnCheck integerGrams directData pair0115 1917 = true :=
  row_decoded_column integerGrams directData pair0115 pair1917 1917 pair_query1917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair1917 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0115
    pair1917 1 49 40 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0115.permutations pair_query1917.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0115 pair1917 115 1917 145 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0115 pair_query1917
    holo_map145 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 40 57 49 137 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0107 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    57 40 49 24 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0124 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 57 1 24 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query3323 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 57 40 1 137 2 21 19 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3340 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_01)

theorem coefficient_0116_0049 :
    rowColumnCheck integerGrams directData pair0116 49 = true :=
  row_decoded_column integerGrams directData pair0116 pair0049 49 pair_query0049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0049 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair0049 1 50 0 49 0 0 0 0 0 pair_query0116.permutations pair_query0049.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair0049 116 49 153 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query0049 holo_map153 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    49 50 8 1 10 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 49 0 50 145 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 49 1 145 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3350 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 0 1 8 1 38 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_0116 :
    rowColumnCheck integerGrams directData pair0116 116 = true :=
  row_decoded_column integerGrams directData pair0116 pair0116 116 pair_query0116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0116 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0116 pair0116 1 50 1 50 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0116.permutations
    pair_query0116.permutations (row_hnum_of_cached_queries integerGrams directData pair0116 pair0116 116 116 153 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0116
    pair_query0116 holo_map153 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 50 50 0 0 1 50 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0117 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 50 1 50 153 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0117 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 50 1 153 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3351 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    50 1 1 0 0 50 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3400 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3351 (by decide +kernel) )) scalar047_03)

theorem coefficient_0116_0178 :
    rowColumnCheck integerGrams directData pair0116 178 = true :=
  row_decoded_column integerGrams directData pair0116 pair0178 178 pair_query0178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0178 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair0178 1 50 2 47 0 0 0 0 0 pair_query0116.permutations pair_query0178.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair0178 116 178 153 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query0178 holo_map153 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2
    47 50 128 1 30 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 47 2 50 25 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0114 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 47 1 25 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 2 1 128 1 18 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_0243 :
    rowColumnCheck integerGrams directData pair0116 243 = true :=
  row_decoded_column integerGrams directData pair0116 pair0243 243 pair_query0243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0243 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0116 pair0243 1 50 3 48 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0116.permutations
    pair_query0243.permutations (row_hnum_of_cached_queries integerGrams directData pair0116 pair0243 116 243 153 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0116 pair_query0243 holo_map153 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 48 50 136 1 20 28 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0070 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 48 3 50 17 1 1 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0115 ordered_query0251 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 48 1 17 1 13 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3353 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 48 3 1 136 1 38 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3398 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1550 (by decide +kernel) )) scalar030_02)

theorem coefficient_0116_0432 :
    rowColumnCheck integerGrams directData pair0116 432 = true :=
  row_decoded_column integerGrams directData pair0116 pair0432 432 pair_query0432.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0432 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair0432 1 50 6 51 0 0 0 0 0 pair_query0116.permutations pair_query0432.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair0432 116 432 153 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query0432 holo_map153 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6
    51 50 132 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 51 6 50 29 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 51 1 29 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3356 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 6 1 132 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0403 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_0667 :
    rowColumnCheck integerGrams directData pair0116 667 = true :=
  row_decoded_column integerGrams directData pair0116 pair0667 667 pair_query0667.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0667 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair0667 1 50 10 52 0 0 0 0 0 pair_query0116.permutations pair_query0667.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair0667 116 667 153 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query0667 holo_map153 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    10 52 50 196 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 52 10 50 93 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 52 1 93 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3360 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 10 1 196 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0671 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_0886 :
    rowColumnCheck integerGrams directData pair0116 886 = true :=
  row_decoded_column integerGrams directData pair0116 pair0886 886 pair_query0886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair0886 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair0886 1 50 14 53 0 0 0 0 0 pair_query0116.permutations pair_query0886.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair0886 116 886 153 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query0886 holo_map153 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    14 53 50 192 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 53 14 50 89 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 53 1 89 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3364 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 14 1 192 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0939 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_1089 :
    rowColumnCheck integerGrams directData pair0116 1089 = true :=
  row_decoded_column integerGrams directData pair0116 pair1089 1089 pair_query1089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair1089 1 50 18 54 0 0 0 0 0 pair_query0116.permutations pair_query1089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair1089 116 1089 153 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query1089 holo_map153 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    18 54 50 130 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 54 18 50 27 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0121 ordered_query1256 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 18 54 1 27 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3368 ordered_query3619 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 18 1 130 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3404 ordered_query1207 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_1405 :
    rowColumnCheck integerGrams directData pair0116 1405 = true :=
  row_decoded_column integerGrams directData pair0116 pair1405 1405 pair_query1405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1405 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair1405 1 50 25 55 0 0 0 0 0 pair_query0116.permutations pair_query1405.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair1405 116 1405 153 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query1405 holo_map153 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    25 55 50 162 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 55 25 50 59 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0122 ordered_query1725 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 25 55 1 59 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3375 ordered_query3686 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 25 1 162 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3405 ordered_query1676 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_1672 :
    rowColumnCheck integerGrams directData pair0116 1672 = true :=
  row_decoded_column integerGrams directData pair0116 pair1672 1672 pair_query1672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1672 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair1672 1 50 32 56 0 0 0 0 0 pair_query0116.permutations pair_query1672.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair1672 116 1672 153 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query1672 holo_map153 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    32 56 50 160 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 56 32 50 57 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0123 ordered_query2194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 32 56 1 57 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3382 ordered_query3753
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 56 32 1 160 2 6 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3406 ordered_query2145 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_1835 :
    rowColumnCheck integerGrams directData pair0116 1835 = true :=
  row_decoded_column integerGrams directData pair0116 pair1835 1835 pair_query1835.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1835 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116
    pair1835 1 50 37 59 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0116.permutations pair_query1835.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0116 pair1835 116 1835 153 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0116 pair_query1835
    holo_map153 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 59 50 9 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0104 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 59 37 50 144 2 9 24 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0126 ordered_query2529 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 59 1 144 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3387
    ordered_query3954 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 37 1 9 2 23 10 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3409 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0116_1865 :
    rowColumnCheck integerGrams directData pair0116 1865 = true :=
  row_decoded_column integerGrams directData pair0116 pair1865 1865 pair_query1865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1865 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair1865 1 50 38 60 0 0 0 0 0 pair_query0116.permutations pair_query1865.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair1865 116 1865 153 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query1865 holo_map153 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    38 60 50 1 1 1 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 60 38 50 152 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 60 1 152 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3388 ordered_query4021
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 38 1 1 1 23 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) )) scalar065_10)

theorem coefficient_0116_1890 :
    rowColumnCheck integerGrams directData pair0116 1890 = true :=
  row_decoded_column integerGrams directData pair0116 pair1890 1890 pair_query1890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1890 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0116 pair1890 1 50 39 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0116.permutations
    pair_query1890.permutations (row_hnum_of_cached_queries integerGrams directData pair0116 pair1890 116 1890 153 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0116
    pair_query1890 holo_map153 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 39 57 50 129 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0106 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    57 39 50 24 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0124 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 57 1 24 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3389 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 57 39 1 129 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3407 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0116_1918 :
    rowColumnCheck integerGrams directData pair0116 1918 = true :=
  row_decoded_column integerGrams directData pair0116 pair1918 1918 pair_query1918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0116 pair1918 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0116 pair1918 1 50 40 58 0 0 0 0 0 pair_query0116.permutations pair_query1918.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0116 pair1918 116 1918 153 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0116 pair_query1918 holo_map153 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    40 58 50 137 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 58 40 50 16 1 1 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 58 1 16 1 23 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query3887
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 58 40 1 137 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3408 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0117_0117 :
    rowColumnCheck integerGrams directData pair0117 117 = true :=
  row_decoded_column integerGrams directData pair0117 pair0117 117 pair_query0117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0117 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0117 pair0117 1 51 1 51 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0117.permutations
    pair_query0117.permutations (row_hnum_of_cached_queries integerGrams directData pair0117 pair0117 117 117 29 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0117
    pair_query0117 holo_map029 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 51 51 0 0 1 51 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0118 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 51 1 51 29 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0118 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 51 1 29 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3418 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    51 1 1 0 0 51 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3468 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3418 (by decide +kernel) )) scalar030_06)

theorem coefficient_0117_0306 :
    rowColumnCheck integerGrams directData pair0117 306 = true :=
  row_decoded_column integerGrams directData pair0117 pair0306 306 pair_query0306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0306 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117
    pair0306 1 51 4 48 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0117.permutations pair_query0306.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0117 pair0306 117 306 29 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0117 pair_query0306 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 48 51 12 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0071 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 4 51 17 1 1 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0115 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 48 1 17 1 14 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3421
    ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 4 1 12 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0117_0367 :
    rowColumnCheck integerGrams directData pair0117 367 = true :=
  row_decoded_column integerGrams directData pair0117 pair0367 367 pair_query0367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0367 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117
    pair0367 1 51 5 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0117.permutations pair_query0367.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0117 pair0367 117 367 29 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0117 pair_query0367 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5 47 51 4 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0072
    ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 5 51 25 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0114 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 5 47 1 25 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3422 ordered_query3150 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 5 1 4 1 18 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3464 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0117_0431 :
    rowColumnCheck integerGrams directData pair0117 431 = true :=
  row_decoded_column integerGrams directData pair0117 pair0431 431 pair_query0431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0431 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117 pair0431 1 51 6 50 0 0 0 0 0 pair_query0117.permutations pair_query0431.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0117 pair0431 117 431 29 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0117 pair_query0431 holo_map029 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6 50
    51 132 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 50 6 51 153 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 50 1 153 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3423 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 6 1 132 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0403 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0117_0490 :
    rowColumnCheck integerGrams directData pair0117 490 = true :=
  row_decoded_column integerGrams directData pair0117 pair0490 490 pair_query0490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0490 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117 pair0490 1 51 7 49 0 0 0 0 0 pair_query0117.permutations pair_query0490.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0117 pair0490 117 490 29 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0117 pair_query0490 holo_map029 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7 49
    51 140 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 49 7 51 145 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 49 1 145 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3424 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 7 1 140 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0470 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0117_0611 :
    rowColumnCheck integerGrams directData pair0117 611 = true :=
  row_decoded_column integerGrams directData pair0117 pair0611 611 pair_query0611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0611 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117 pair0611 1 51 9 53 0 0 0 0 0 pair_query0117.permutations pair_query0611.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0117 pair0611 117 611 29 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0117 pair_query0611 holo_map029 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 53
    51 68 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 53 9 51 89 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 9 53 1 89 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3426 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 9 1 68 1 28 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0117_0832 :
    rowColumnCheck integerGrams directData pair0117 832 = true :=
  row_decoded_column integerGrams directData pair0117 pair0832 832 pair_query0832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair0832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117 pair0832 1 51 13 52 0 0 0 0 0 pair_query0117.permutations pair_query0832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0117 pair0832 117 832 29 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0117 pair_query0832 holo_map029 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 52
    51 64 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 52 13 51 93 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 52 1 93 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3430 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 13 1 64 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0872 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0117_1866 :
    rowColumnCheck integerGrams directData pair0117 1866 = true :=
  row_decoded_column integerGrams directData pair0117 pair1866 1866 pair_query1866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair1866 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117 pair1866 1 51 38 61 0 0 0 0 0 pair_query0117.permutations pair_query1866.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0117 pair1866 117 1866 29 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0117 pair_query1866 holo_map029 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    61 51 1 1 1 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 38 51 28 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 61 1 28 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3455 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 38 1 1 1 24 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3478 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0971 (by decide +kernel) )) scalar065_10)

theorem coefficient_0117_1944 :
    rowColumnCheck integerGrams directData pair0117 1944 = true :=
  row_decoded_column integerGrams directData pair0117 pair1944 1944 pair_query1944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0117 pair1944 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0117 pair1944 1 51 41 58 0 0 0 0 0 pair_query0117.permutations pair_query1944.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0117 pair1944 117 1944 29 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0117 pair_query1944 holo_map029 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 41
    58 51 13 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 41 51 16 1 1 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 58 1 16 1 24 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0971 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 41 1 13 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3475
    ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0118_0118 :
    rowColumnCheck integerGrams directData pair0118 118 = true :=
  row_decoded_column integerGrams directData pair0118 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0118 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0118 pair0118 1 52 1 52 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0118.permutations
    pair_query0118.permutations (row_hnum_of_cached_queries integerGrams directData pair0118 pair0118 118 118 93 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0118
    pair_query0118 holo_map093 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 52 52 0 0 1 52 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0119 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 52 1 52 93 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0119 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 52 1 93 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3485 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    52 1 1 0 0 52 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3536 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3485 (by decide +kernel) )) scalar030_06)

theorem coefficient_0118_0373 :
    rowColumnCheck integerGrams directData pair0118 373 = true :=
  row_decoded_column integerGrams directData pair0118 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0373 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118 pair0373 1 52 5 53 0 0 0 0 0 pair_query0118.permutations pair_query0373.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0118 pair0373 118 373 93 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0118 pair_query0373 holo_map093 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    53 52 4 1 1 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 53 5 52 89 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 5 53 1 89 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3489 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 5 1 4 1 28 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0118_0548 :
    rowColumnCheck integerGrams directData pair0118 548 = true :=
  row_decoded_column integerGrams directData pair0118 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0548 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118
    pair0548 1 52 8 48 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0118.permutations pair_query0548.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0118 pair0548 118 548 93 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0118 pair_query0548 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 48 52 76 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0075 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 8 52 17 1 1 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0115 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 48 1 17 1 15 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3492
    ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 8 1 76 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0118_0605 :
    rowColumnCheck integerGrams directData pair0118 605 = true :=
  row_decoded_column integerGrams directData pair0118 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0605 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118
    pair0605 1 52 9 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0118.permutations pair_query0605.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0118 pair0605 118 605 93 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0118 pair_query0605 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 47 52 68 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0076 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 9 52 25 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0114 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 9 47 1 25 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3493 ordered_query3150 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 9 1 68 1 18 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3531 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0118_0665 :
    rowColumnCheck integerGrams directData pair0118 665 = true :=
  row_decoded_column integerGrams directData pair0118 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0665 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118 pair0665 1 52 10 50 0 0 0 0 0 pair_query0118.permutations pair_query0665.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0118 pair0665 118 665 93 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0118 pair_query0665 holo_map093 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 50
    52 196 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 50 10 52 153 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 50 1 153 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3494 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 10 1 196 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0671
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0118_0720 :
    rowColumnCheck integerGrams directData pair0118 720 = true :=
  row_decoded_column integerGrams directData pair0118 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0720 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118 pair0720 1 52 11 49 0 0 0 0 0 pair_query0118.permutations pair_query0720.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0118 pair0720 118 720 93 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0118 pair_query0720 holo_map093 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 49
    52 204 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 49 11 52 145 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 49 1 145 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3495 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 11 1 204 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0738
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0118_0831 :
    rowColumnCheck integerGrams directData pair0118 831 = true :=
  row_decoded_column integerGrams directData pair0118 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair0831 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118 pair0831 1 52 13 51 0 0 0 0 0 pair_query0118.permutations pair_query0831.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0118 pair0831 118 831 93 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0118 pair_query0831 holo_map093 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13
    51 52 64 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 51 13 52 29 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 51 1 29 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3497 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 13 1 64 1 28 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0872 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0118_1867 :
    rowColumnCheck integerGrams directData pair0118 1867 = true :=
  row_decoded_column integerGrams directData pair0118 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair1867 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118 pair1867 1 52 38 62 0 0 0 0 0 pair_query0118.permutations pair_query1867.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0118 pair1867 118 1867 93 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0118 pair_query1867 holo_map093 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    62 52 1 1 1 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 62 38 52 92 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 62 1 92 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3522 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 38 1 1 1 25 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3546 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1011 (by decide +kernel) )) scalar065_10)

theorem coefficient_0118_1969 :
    rowColumnCheck integerGrams directData pair0118 1969 = true :=
  row_decoded_column integerGrams directData pair0118 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0118 pair1969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0118 pair1969 1 52 42 58 0 0 0 0 0 pair_query0118.permutations pair_query1969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0118 pair1969 118 1969 93 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0118 pair_query1969 holo_map093 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 42
    58 52 77 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 42 52 16 1 1 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 58 1 16 1 25 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58 42 1 77 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3542
    ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0119_0119 :
    rowColumnCheck integerGrams directData pair0119 119 = true :=
  row_decoded_column integerGrams directData pair0119 pair0119 119 pair_query0119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0119 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0119 pair0119 1 53 1 53 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0119.permutations
    pair_query0119.permutations (row_hnum_of_cached_queries integerGrams directData pair0119 pair0119 119 119 89 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0119
    pair_query0119 holo_map089 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 53 53 0 0 1 53 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0120 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 53 1 53 89 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0120 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 53 1 89 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3552 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    53 1 1 0 0 53 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3604 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3552 (by decide +kernel) )) scalar030_06)

theorem coefficient_0119_0372 :
    rowColumnCheck integerGrams directData pair0119 372 = true :=
  row_decoded_column integerGrams directData pair0119 pair0372 372 pair_query0372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0372 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119 pair0372 1 53 5 52 0 0 0 0 0 pair_query0119.permutations pair_query0372.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0119 pair0372 119 372 89 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0119 pair_query0372 holo_map089 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    52 53 4 1 1 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 52 5 53 93 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 5 52 1 93 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3556 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 5 1 4 1 38 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0119_0609 :
    rowColumnCheck integerGrams directData pair0119 609 = true :=
  row_decoded_column integerGrams directData pair0119 pair0609 609 pair_query0609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0609 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119 pair0609 1 53 9 51 0 0 0 0 0 pair_query0119.permutations pair_query0609.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0119 pair0609 119 609 89 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0119 pair_query0609 holo_map089 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9
    51 53 68 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 51 9 53 29 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 51 1 29 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3560 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 9 1 68 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0604 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0119_0774 :
    rowColumnCheck integerGrams directData pair0119 774 = true :=
  row_decoded_column integerGrams directData pair0119 pair0774 774 pair_query0774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0774 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119
    pair0774 1 53 12 48 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0119.permutations pair_query0774.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0119 pair0774 119 774 89 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0119 pair_query0774 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 12 48 53 72 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0079 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 12 53 17 1 1 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0115 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12 48 1 17 1 16 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3563
    ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 12 1 72 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0119_0827 :
    rowColumnCheck integerGrams directData pair0119 827 = true :=
  row_decoded_column integerGrams directData pair0119 pair0827 827 pair_query0827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0827 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119
    pair0827 1 53 13 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0119.permutations pair_query0827.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0119 pair0827 119 827 89 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0119 pair_query0827 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 47 53 64 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0080 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 13 53 25 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0114 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 13 47 1 25 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3564 ordered_query3150 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 13 1 64 1 18 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3598 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0119_0883 :
    rowColumnCheck integerGrams directData pair0119 883 = true :=
  row_decoded_column integerGrams directData pair0119 pair0883 883 pair_query0883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0883 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119 pair0883 1 53 14 50 0 0 0 0 0 pair_query0119.permutations pair_query0883.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0119 pair0883 119 883 89 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0119 pair_query0883 holo_map089 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 14 50
    53 192 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 50 14 53 153 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 50 1 153 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3565 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 14 1 192 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0939
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0119_0934 :
    rowColumnCheck integerGrams directData pair0119 934 = true :=
  row_decoded_column integerGrams directData pair0119 pair0934 934 pair_query0934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair0934 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119 pair0934 1 53 15 49 0 0 0 0 0 pair_query0119.permutations pair_query0934.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0119 pair0934 119 934 89 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0119 pair_query0934 holo_map089 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 15 49
    53 200 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 49 15 53 145 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 49 1 145 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3566 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 15 1 200 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query1006
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0119_1868 :
    rowColumnCheck integerGrams directData pair0119 1868 = true :=
  row_decoded_column integerGrams directData pair0119 pair1868 1868 pair_query1868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair1868 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119 pair1868 1 53 38 63 0 0 0 0 0 pair_query0119.permutations pair_query1868.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0119 pair1868 119 1868 89 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0119 pair_query1868 holo_map089 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    63 53 1 1 1 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 63 38 53 88 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 63 1 88 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3589 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 38 1 1 1 26 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3614 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1051 (by decide +kernel) )) scalar065_10)

theorem coefficient_0119_1993 :
    rowColumnCheck integerGrams directData pair0119 1993 = true :=
  row_decoded_column integerGrams directData pair0119 pair1993 1993 pair_query1993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0119 pair1993 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0119 pair1993 1 53 43 58 0 0 0 0 0 pair_query0119.permutations pair_query1993.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0119 pair1993 119 1993 89 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0119 pair_query1993 holo_map089 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 43
    58 53 73 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 43 53 16 1 1 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 58 1 16 1 26 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 58 43 1 73 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3609
    ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0120_0120 :
    rowColumnCheck integerGrams directData pair0120 120 = true :=
  row_decoded_column integerGrams directData pair0120 pair0120 120 pair_query0120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair0120 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0120 pair0120 1 54 1 54 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0120.permutations
    pair_query0120.permutations (row_hnum_of_cached_queries integerGrams directData pair0120 pair0120 120 120 27 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0120
    pair_query0120 holo_map027 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 54 54 0 0 1 54 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0121 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 54 1 54 27 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0121 ordered_query0121 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 1 54 1 27 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3619 ordered_query3619 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    54 1 1 0 0 54 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3672 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3619 (by decide +kernel) )) scalar030_06)

theorem coefficient_0120_0984 :
    rowColumnCheck integerGrams directData pair0120 984 = true :=
  row_decoded_column integerGrams directData pair0120 pair0984 984 pair_query0984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair0984 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120
    pair0984 1 54 16 48 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0120.permutations pair_query0984.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0120 pair0984 120 984 27 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0120 pair_query0984 holo_map027
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 48 54 10 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0083 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 16 54 17 1 1 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0115 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 16 48 1 17 1 17 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3634
    ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 16 1 10 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3666 ordered_query1073 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0120_1033 :
    rowColumnCheck integerGrams directData pair0120 1033 = true :=
  row_decoded_column integerGrams directData pair0120 pair1033 1033 pair_query1033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair1033 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120
    pair1033 1 54 17 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0120.permutations pair_query1033.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0120 pair1033 120 1033 27 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0120 pair_query1033 holo_map027
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17 47 54 2 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0084 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47
    17 54 25 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0114 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 47 1 25 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3635
    ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 17 1 2 1 18 11 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3665 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0120_1085 :
    rowColumnCheck integerGrams directData pair0120 1085 = true :=
  row_decoded_column integerGrams directData pair0120 pair1085 1085 pair_query1085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair1085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120 pair1085 1 54 18 50 0 0 0 0 0 pair_query0120.permutations pair_query1085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0120 pair1085 120 1085 27 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0120 pair_query1085 holo_map027 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 18 50
    54 130 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 50 18 54 153 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 50 1 153 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3636 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 18 1 130 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3668 ordered_query1207
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0120_1132 :
    rowColumnCheck integerGrams directData pair0120 1132 = true :=
  row_decoded_column integerGrams directData pair0120 pair1132 1132 pair_query1132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair1132 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120 pair1132 1 54 19 49 0 0 0 0 0 pair_query0120.permutations pair_query1132.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0120 pair1132 120 1132 27 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0120 pair_query1132 holo_map027 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 19 49
    54 138 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 49 19 54 145 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 49 1 145 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3637 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 19 1 138 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3667 ordered_query1274
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0120_1364 :
    rowColumnCheck integerGrams directData pair0120 1364 = true :=
  row_decoded_column integerGrams directData pair0120 pair1364 1364 pair_query1364.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair1364 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120 pair1364 1 54 24 56 0 0 0 0 0 pair_query0120.permutations pair_query1364.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0120 pair1364 120 1364 27 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0120 pair_query1364 holo_map027 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 56
    54 34 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0091 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 56 24 54 57 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0123 ordered_query1662 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 24 56 1 57 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3642 ordered_query3753
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 24 1 34 1 28 11 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0120_1636 :
    rowColumnCheck integerGrams directData pair0120 1636 = true :=
  row_decoded_column integerGrams directData pair0120 pair1636 1636 pair_query1636.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair1636 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120 pair1636 1 54 31 55 0 0 0 0 0 pair_query0120.permutations pair_query1636.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0120 pair1636 120 1636 27 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0120 pair_query1636 holo_map027 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 55
    54 32 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0098 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 55 31 54 59 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0122 ordered_query2131 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 31 55 1 59 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3649 ordered_query3686 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 31 1 32 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query2078
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0120_1869 :
    rowColumnCheck integerGrams directData pair0120 1869 = true :=
  row_decoded_column integerGrams directData pair0120 pair1869 1869 pair_query1869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair1869 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120 pair1869 1 54 38 64 0 0 0 0 0 pair_query0120.permutations pair_query1869.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0120 pair1869 120 1869 27 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0120 pair_query1869 holo_map027 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    64 54 1 1 1 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 64 38 54 26 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0131 ordered_query2600 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 38 64 1 26 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3656 ordered_query4289
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 38 1 1 1 27 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0120_2016 :
    rowColumnCheck integerGrams directData pair0120 2016 = true :=
  row_decoded_column integerGrams directData pair0120 pair2016 2016 pair_query2016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0120 pair2016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0120 pair2016 1 54 44 58 0 0 0 0 0 pair_query0120.permutations pair_query2016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0120 pair2016 120 2016 27 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0120 pair_query2016 holo_map027 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 44
    58 54 11 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0111 ordered_query3940 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 44 54 16 1 1 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 58 1 16 1 27 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3662 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 58 44 1 11 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3676
    ordered_query2949 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0121_0121 :
    rowColumnCheck integerGrams directData pair0121 121 = true :=
  row_decoded_column integerGrams directData pair0121 pair0121 121 pair_query0121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair0121 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0121 pair0121 1 55 1 55 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0121.permutations
    pair_query0121.permutations (row_hnum_of_cached_queries integerGrams directData pair0121 pair0121 121 121 59 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0121
    pair_query0121 holo_map059 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 55 55 0 0 1 55 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0122 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 55 1 55 59 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0122 ordered_query0122 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 1 55 1 59 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3686 ordered_query3686 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    55 1 1 0 0 55 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3740 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3686 (by decide +kernel) )) scalar030_06)

theorem coefficient_0121_1042 :
    rowColumnCheck integerGrams directData pair0121 1042 = true :=
  row_decoded_column integerGrams directData pair0121 pair1042 1042 pair_query1042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121 pair1042 1 55 17 56 0 0 0 0 0 pair_query0121.permutations pair_query1042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0121 pair1042 121 1042 59 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1042 holo_map059 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17
    56 55 2 1 1 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0084 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 56 17 55 57 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0123 ordered_query1194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 17 56 1 57 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3702 ordered_query3753
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 17 1 2 1 28 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0121_1313 :
    rowColumnCheck integerGrams directData pair0121 1313 = true :=
  row_decoded_column integerGrams directData pair0121 pair1313 1313 pair_query1313.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1313 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121
    pair1313 1 55 23 48 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0121.permutations pair_query1313.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0121 pair1313 121 1313 59 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1313 holo_map059
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23 48 55 42 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0090 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 23 55 17 1 1 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0115 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 48 1 17 1 18 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3708
    ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 23 1 42 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3733 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0121_1355 :
    rowColumnCheck integerGrams directData pair0121 1355 = true :=
  row_decoded_column integerGrams directData pair0121 pair1355 1355 pair_query1355.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1355 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121
    pair1355 1 55 24 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0121.permutations pair_query1355.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0121 pair1355 121 1355 59 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1355 holo_map059
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 47 55 34 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0091 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47
    24 55 25 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0114 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 47 1 25 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3709
    ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 24 1 34 1 18 11 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3732 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0121_1400 :
    rowColumnCheck integerGrams directData pair0121 1400 = true :=
  row_decoded_column integerGrams directData pair0121 pair1400 1400 pair_query1400.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1400 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121 pair1400 1 55 25 50 0 0 0 0 0 pair_query0121.permutations pair_query1400.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0121 pair1400 121 1400 59 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1400 holo_map059 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 25 50
    55 162 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 50 25 55 153 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 50 1 153 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3710 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 25 1 162 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3735 ordered_query1676
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0121_1440 :
    rowColumnCheck integerGrams directData pair0121 1440 = true :=
  row_decoded_column integerGrams directData pair0121 pair1440 1440 pair_query1440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1440 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121 pair1440 1 55 26 49 0 0 0 0 0 pair_query0121.permutations pair_query1440.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0121 pair1440 121 1440 59 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1440 holo_map059 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 26 49
    55 170 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0093 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 49 26 55 145 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 49 1 145 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3711 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 26 1 170 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3734 ordered_query1743
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0121_1635 :
    rowColumnCheck integerGrams directData pair0121 1635 = true :=
  row_decoded_column integerGrams directData pair0121 pair1635 1635 pair_query1635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1635 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121 pair1635 1 55 31 54 0 0 0 0 0 pair_query0121.permutations pair_query1635.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0121 pair1635 121 1635 59 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1635 holo_map059 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31
    54 55 32 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0098 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 54 31 55 27 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0121 ordered_query2132 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 31 54 1 27 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3716 ordered_query3619 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 31 1 32 1 28 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query2078
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0121_1870 :
    rowColumnCheck integerGrams directData pair0121 1870 = true :=
  row_decoded_column integerGrams directData pair0121 pair1870 1870 pair_query1870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair1870 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121 pair1870 1 55 38 65 0 0 0 0 0 pair_query0121.permutations pair_query1870.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0121 pair1870 121 1870 59 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0121 pair_query1870 holo_map059 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    65 55 1 1 1 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 65 38 55 58 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0132 ordered_query2601 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 38 65 1 58 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3723 ordered_query4356
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 38 1 1 1 28 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0121_2038 :
    rowColumnCheck integerGrams directData pair0121 2038 = true :=
  row_decoded_column integerGrams directData pair0121 pair2038 2038 pair_query2038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0121 pair2038 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0121 pair2038 1 55 45 58 0 0 0 0 0 pair_query0121.permutations pair_query2038.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0121 pair2038 121 2038 59 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0121 pair_query2038 holo_map059 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 45
    58 55 43 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0112 ordered_query3941 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 45 55 16 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 58 1 16 1 28 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 58 45 1 43 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3743
    ordered_query3016 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0122_0122 :
    rowColumnCheck integerGrams directData pair0122 122 = true :=
  row_decoded_column integerGrams directData pair0122 pair0122 122 pair_query0122.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair0122 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0122 pair0122 1 56 1 56 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0122.permutations
    pair_query0122.permutations (row_hnum_of_cached_queries integerGrams directData pair0122 pair0122 122 122 57 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0122
    pair_query0122 holo_map057 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 56 56 0 0 1 56 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0123 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 56 1 56 57 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0123 ordered_query0123 First066Data.first066_mixed_map057
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 1 56 1 57 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3753 ordered_query3753 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 1 1 0 0 56 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3808 ordered_query0068
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3753 (by decide +kernel) )) scalar030_06)

theorem coefficient_0122_1041 :
    rowColumnCheck integerGrams directData pair0122 1041 = true :=
  row_decoded_column integerGrams directData pair0122 pair1041 1041 pair_query1041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1041 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122 pair1041 1 56 17 55 0 0 0 0 0 pair_query0122.permutations pair_query1041.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0122 pair1041 122 1041 57 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1041 holo_map057 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17
    55 56 2 1 1 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0084 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 55 17 56 59 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0122 ordered_query1195 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 17 55 1 59 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3769 ordered_query3686 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 17 1 2 1 38 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3807 ordered_query1140
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0122_1362 :
    rowColumnCheck integerGrams directData pair0122 1362 = true :=
  row_decoded_column integerGrams directData pair0122 pair1362 1362 pair_query1362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1362 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122 pair1362 1 56 24 54 0 0 0 0 0 pair_query0122.permutations pair_query1362.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0122 pair1362 122 1362 57 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1362 holo_map057 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24
    54 56 34 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0091 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 54 24 56 27 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0121 ordered_query1664 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 24 54 1 27 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3776 ordered_query3619 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 24 1 34 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query1609
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0122_1593 :
    rowColumnCheck integerGrams directData pair0122 1593 = true :=
  row_decoded_column integerGrams directData pair0122 pair1593 1593 pair_query1593.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1593 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122
    pair1593 1 56 30 48 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0122.permutations pair_query1593.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0122 pair1593 122 1593 57 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1593 holo_map057
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 30 48 56 40 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0097 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48
    30 56 17 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0115 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 48 1 17 1 19 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3782 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 48 30 1 40 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3800 ordered_query2011 First066Data.first066_mixed_map040
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) )) scalar030_04)

theorem coefficient_0122_1628 :
    rowColumnCheck integerGrams directData pair0122 1628 = true :=
  row_decoded_column integerGrams directData pair0122 pair1628 1628 pair_query1628.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1628 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122
    pair1628 1 56 31 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0122.permutations pair_query1628.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0122 pair1628 122 1628 57 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1628 holo_map057
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 47 56 32 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0098 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47
    31 56 25 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0114 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 47 1 25 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3783
    ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 31 1 32 1 18 11 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3799 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0122_1666 :
    rowColumnCheck integerGrams directData pair0122 1666 = true :=
  row_decoded_column integerGrams directData pair0122 pair1666 1666 pair_query1666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1666 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122 pair1666 1 56 32 50 0 0 0 0 0 pair_query0122.permutations pair_query1666.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0122 pair1666 122 1666 57 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1666 holo_map057 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 32 50
    56 160 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 50 32 56 153 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 50 1 153 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3784 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50 32 1 160 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3802 ordered_query2145
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0122_1699 :
    rowColumnCheck integerGrams directData pair0122 1699 = true :=
  row_decoded_column integerGrams directData pair0122 pair1699 1699 pair_query1699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1699 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122 pair1699 1 56 33 49 0 0 0 0 0 pair_query0122.permutations pair_query1699.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0122 pair1699 122 1699 57 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1699 holo_map057 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 33 49
    56 168 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0100 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 49 33 56 145 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 49 1 145 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3785 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 49 33 1 168 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3801 ordered_query2212
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0122_1871 :
    rowColumnCheck integerGrams directData pair0122 1871 = true :=
  row_decoded_column integerGrams directData pair0122 pair1871 1871 pair_query1871.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair1871 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122 pair1871 1 56 38 66 0 0 0 0 0 pair_query0122.permutations pair_query1871.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0122 pair1871 122 1871 57 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0122 pair_query1871 holo_map057 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    66 56 1 1 1 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 66 38 56 56 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0133 ordered_query2602 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 38 66 1 56 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3790 ordered_query4423
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 38 1 1 1 29 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0122_2059 :
    rowColumnCheck integerGrams directData pair0122 2059 = true :=
  row_decoded_column integerGrams directData pair0122 pair2059 2059 pair_query2059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0122 pair2059 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0122 pair2059 1 56 46 58 0 0 0 0 0 pair_query0122.permutations pair_query2059.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0122 pair2059 122 2059 57 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0122 pair_query2059 holo_map057 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 46
    58 56 41 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0113 ordered_query3942 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 58 46 56 16 1 1 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 58 1 16 1 29 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query3887
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 58 46 1 41 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3810 ordered_query3083 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
