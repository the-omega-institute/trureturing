/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch003.coefficient_0144_0269
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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

theorem coefficient_0144_0269 :
    rowColumnCheck integerGrams directData pair0144 269 = true :=
  row_decoded_column integerGrams directData pair0144 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0269 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0144 pair0269 2 13 4 11 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0144.permutations
    pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData pair0144 pair0269 144 269 192 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0144
    pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 11 13 140 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0138 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 4 13 76 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0145 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 11 2 76 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0875
    ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 4 2 140 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0882 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0144_0330 :
    rowColumnCheck integerGrams directData pair0144 330 = true :=
  row_decoded_column integerGrams directData pair0144 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0330 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair0330 2 13 5 10 0 0 0 0 0 pair_query0144.permutations pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair0330 144 330 192 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    5 10 13 132 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 10 5 13 68 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 10 2 68 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 5 2 132 2 27 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0337
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_0390 :
    rowColumnCheck integerGrams directData pair0144 390 = true :=
  row_decoded_column integerGrams directData pair0144 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0390 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair0390 2 13 6 9 0 0 0 0 0 pair_query0144.permutations pair_query0390.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair0390 144 390 192 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query0390 holo_map192 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    6 9 13 4 1 2 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 9 6 13 196 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 9 2 196 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 6 2 4 1 31 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_0449 :
    rowColumnCheck integerGrams directData pair0144 449 = true :=
  row_decoded_column integerGrams directData pair0144 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0449 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144
    pair0449 2 13 7 8 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0144.permutations pair_query0449.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0144 pair0449 144 449 192 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0144 pair_query0449
    holo_map192 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7 8 13 12 2 8 20 28 1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0141 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 7 13 204 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 8 2 204 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0538 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 7 2 12 2 25 19 28 1 1 34242231940427512342629963675
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0879 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) )) scalar030_01)

theorem coefficient_0144_1105 :
    rowColumnCheck integerGrams directData pair0144 1105 = true :=
  row_decoded_column integerGrams directData pair0144 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair1105 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair1105 2 13 19 22 0 0 0 0 0 pair_query0144.permutations pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair1105 144 1105 192 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 22 13 10 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 22 19 13 202 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 22 2 202 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0890 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 19 2 10 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_1420 :
    rowColumnCheck integerGrams directData pair0144 1420 = true :=
  row_decoded_column integerGrams directData pair0144 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair1420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair1420 2 13 26 29 0 0 0 0 0 pair_query0144.permutations pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair1420 144 1420 192 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 29 13 42 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 26 13 234 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 29 2 234 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0897 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 26 2 42 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_1686 :
    rowColumnCheck integerGrams directData pair0144 1686 = true :=
  row_decoded_column integerGrams directData pair0144 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair1686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair1686 2 13 33 36 0 0 0 0 0 pair_query0144.permutations pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair1686 144 1686 192 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 36 13 40 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 33 13 232 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33 36 2 232 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0904 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 33 2 40 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_1903 :
    rowColumnCheck integerGrams directData pair0144 1903 = true :=
  row_decoded_column integerGrams directData pair0144 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair1903 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair1903 2 13 40 43 0 0 0 0 0 pair_query0144.permutations pair_query1903.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair1903 144 1903 192 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query1903 holo_map192 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 43 13 9 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 43 40 13 201 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 43 2 201 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0911 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 40 2 9 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query2682 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_2128 :
    rowColumnCheck integerGrams directData pair0144 2128 = true :=
  row_decoded_column integerGrams directData pair0144 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair2128 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair2128 2 13 50 53 0 0 0 0 0 pair_query0144.permutations pair_query2128.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair2128 144 2128 192 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query2128 holo_map192 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 53 13 25 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 50 13 217 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50 53 2 217 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0921 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 50 2 25 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query3352 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_2253 :
    rowColumnCheck integerGrams directData pair0144 2253 = true :=
  row_decoded_column integerGrams directData pair0144 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair2253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair2253 2 13 60 63 0 0 0 0 0 pair_query0144.permutations pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair2253 144 2253 192 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 63 13 24 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 60 13 216 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60 63 2 216 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0931 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 60 2 24 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0934 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_0012 :
    rowColumnCheck integerGrams directData pair0145 12 = true :=
  row_decoded_column integerGrams directData pair0145 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0012 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0145 pair0012 2 14 0 12 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0145.permutations
    pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData pair0145 pair0012 145 12 64 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0145
    pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 12 14 136 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    12 0 14 200 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0146 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 12 2 200 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0938
    ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 0 2 136 1 13 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0950 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0145_0079 :
    rowColumnCheck integerGrams directData pair0145 79 = true :=
  row_decoded_column integerGrams directData pair0145 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0079 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0145 pair0079 2 14 1 13 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0145.permutations
    pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData pair0145 pair0079 145 79 64 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0145
    pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 13 14 128 1 20 33 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 13 1 14 192 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0147 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 13 2 192 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0939 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 13 1 2 128 1 23 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0951 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950 (by decide +kernel) )) scalar057_01)

theorem coefficient_0145_0145 :
    rowColumnCheck integerGrams directData pair0145 145 = true :=
  row_decoded_column integerGrams directData pair0145 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0145 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0145 pair0145 2 14 2 14 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0145.permutations
    pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData pair0145 pair0145 145 145 64 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0145
    pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 14 14 0 0 2 14 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0148 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 14 2 14 64 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 14 2 64 1 12 12 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0940 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    14 2 2 0 0 14 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0952 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0940 (by decide +kernel) )) scalar057_06)

theorem coefficient_0145_0210 :
    rowColumnCheck integerGrams directData pair0145 210 = true :=
  row_decoded_column integerGrams directData pair0145 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0210 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0145 pair0210 2 14 3 15 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0145.permutations
    pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData pair0145 pair0210 145 210 64 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0145
    pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 15 14 8 1 20 33 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 3 14 72 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0149 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 15 2 72 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0941
    ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 3 2 8 1 23 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0953 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0145_0266 :
    rowColumnCheck integerGrams directData pair0145 266 = true :=
  row_decoded_column integerGrams directData pair0145 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair0266 2 14 4 8 0 0 0 0 0 pair_query0145.permutations pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair0266 145 266 64 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4
    8 14 140 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 8 4 14 204 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 8 2 204 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 4 2 140 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0270 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_0329 :
    rowColumnCheck integerGrams directData pair0145 329 = true :=
  row_decoded_column integerGrams directData pair0145 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair0329 2 14 5 9 0 0 0 0 0 pair_query0145.permutations pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair0329 145 329 64 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    9 14 132 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 9 5 14 196 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 9 2 196 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 5 2 132 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0337
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_0391 :
    rowColumnCheck integerGrams directData pair0145 391 = true :=
  row_decoded_column integerGrams directData pair0145 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0391 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair0391 2 14 6 10 0 0 0 0 0 pair_query0145.permutations pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair0391 145 391 64 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    10 14 4 1 2 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 10 6 14 68 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0102
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 10 2 68 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 6 2 4 1 32 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_0452 :
    rowColumnCheck integerGrams directData pair0145 452 = true :=
  row_decoded_column integerGrams directData pair0145 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0452 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair0452 2 14 7 11 0 0 0 0 0 pair_query0145.permutations pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair0452 145 452 64 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    11 14 12 2 8 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 11 7 14 76 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 11 2 76 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 7 2 12 2 26 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_0958 :
    rowColumnCheck integerGrams directData pair0145 958 = true :=
  row_decoded_column integerGrams directData pair0145 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair0958 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145
    pair0958 2 14 16 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0145.permutations pair_query0958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0145 pair0958 145 958 64 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0145 pair_query0958 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 22 14 138 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 22 16 14 202 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 16 22 2 202 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1476 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 16 2 138 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0960 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0145_1151 :
    rowColumnCheck integerGrams directData pair0145 1151 = true :=
  row_decoded_column integerGrams directData pair0145 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair1151 2 14 20 21 0 0 0 0 0 pair_query0145.permutations pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair1151 145 1151 64 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 21 14 142 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 21 20 14 206 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 21 2 206 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0958 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 20 2 142 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0959 ordered_query1342 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_1294 :
    rowColumnCheck integerGrams directData pair0145 1294 = true :=
  row_decoded_column integerGrams directData pair0145 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1294 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145
    pair1294 2 14 23 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0145.permutations pair_query1294.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0145 pair1294 145 1294 64 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1294 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 29 14 170 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 29 23 14 234 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 23 29 2 234 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1945 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 23 2 170 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0967 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0145_1459 :
    rowColumnCheck integerGrams directData pair0145 1459 = true :=
  row_decoded_column integerGrams directData pair0145 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair1459 2 14 27 28 0 0 0 0 0 pair_query0145.permutations pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair1459 145 1459 64 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    27 28 14 174 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 27 14 238 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 28 2 238 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0965 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 27 2 174 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0966 ordered_query1811 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_1581 :
    rowColumnCheck integerGrams directData pair0145 1581 = true :=
  row_decoded_column integerGrams directData pair0145 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1581 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145
    pair1581 2 14 30 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0145.permutations pair_query1581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0145 pair1581 145 1581 64 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1581 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 36 14 168 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 36
    30 14 232 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0170 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 30 36 2 232 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0968
    ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 30 2 168 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0974 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0145_1718 :
    rowColumnCheck integerGrams directData pair0145 1718 = true :=
  row_decoded_column integerGrams directData pair0145 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair1718 2 14 34 35 0 0 0 0 0 pair_query0145.permutations pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair1718 145 1718 64 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    34 35 14 172 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 34 14 236 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 35 2 236 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0972 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 34 2 172 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0973 ordered_query2280 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_1819 :
    rowColumnCheck integerGrams directData pair0145 1819 = true :=
  row_decoded_column integerGrams directData pair0145 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1819 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145
    pair1819 2 14 37 43 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0145.permutations pair_query1819.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0145 pair1819 145 1819 64 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1819 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 43 14 137 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 43 37 14 201 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0177 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 37 43 2 201 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0975 ordered_query2883 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 37 2 137 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0981 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0145_1928 :
    rowColumnCheck integerGrams directData pair0145 1928 = true :=
  row_decoded_column integerGrams directData pair0145 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair1928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair1928 2 14 41 42 0 0 0 0 0 pair_query0145.permutations pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair1928 145 1928 64 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 42 14 141 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 42 41 14 205 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 42 2 205 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0979 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 41 2 141 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0980 ordered_query2749 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_2074 :
    rowColumnCheck integerGrams directData pair0145 2074 = true :=
  row_decoded_column integerGrams directData pair0145 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair2074 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145
    pair2074 2 14 47 53 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0145.permutations pair_query2074.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0145 pair2074 145 2074 64 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0145 pair_query2074 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 53 14 153 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 53 47 14 217 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0187 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 14 47 53 2 217 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0985 ordered_query3553 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 47 2 153 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0991 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0145_2143 :
    rowColumnCheck integerGrams directData pair0145 2143 = true :=
  row_decoded_column integerGrams directData pair0145 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair2143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair2143 2 14 51 52 0 0 0 0 0 pair_query0145.permutations pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair2143 145 2143 64 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    51 52 14 157 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 51 14 221 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 52 2 221 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0989 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 51 2 157 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0990 ordered_query3419 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0145_2229 :
    rowColumnCheck integerGrams directData pair0145 2229 = true :=
  row_decoded_column integerGrams directData pair0145 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair2229 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145
    pair2229 2 14 57 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0145.permutations pair_query2229.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0145 pair2229 145 2229 64 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0145 pair_query2229 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 63 14 152 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0191 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 63
    57 14 216 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0197 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 57 63 2 216 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0995
    ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 57 2 152 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1001 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0145_2258 :
    rowColumnCheck integerGrams directData pair0145 2258 = true :=
  row_decoded_column integerGrams directData pair0145 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0145 pair2258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0145 pair2258 2 14 61 62 0 0 0 0 0 pair_query0145.permutations pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0145 pair2258 145 2258 64 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0145 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    61 62 14 156 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 61 14 220 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 62 2 220 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0999 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 61 2 156 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1000 ordered_query4089 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_0013 :
    rowColumnCheck integerGrams directData pair0146 13 = true :=
  row_decoded_column integerGrams directData pair0146 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair0013 2 15 0 13 0 0 0 0 0 pair_query0146.permutations pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair0013 146 13 72 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 13
    15 136 1 10 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 13 0 15 192 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 13 2 192 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 0 2 136 1 33 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_0078 :
    rowColumnCheck integerGrams directData pair0146 78 = true :=
  row_decoded_column integerGrams directData pair0146 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair0078 2 15 1 12 0 0 0 0 0 pair_query0146.permutations pair_query0078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair0078 146 78 72 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query0078 holo_map072 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 12
    15 128 1 20 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0803 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 12 1 15 200 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 12 2 200 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 1 2 128 1 13 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_0146 :
    rowColumnCheck integerGrams directData pair0146 146 = true :=
  row_decoded_column integerGrams directData pair0146 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0146 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0146 pair0146 2 15 2 15 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0146.permutations
    pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData pair0146 pair0146 146 146 72 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0146
    pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 15 15 0 0 2 15 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0149 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 15 2 15 72 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 15 2 72 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1007 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    15 2 2 0 0 15 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1020 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1007 (by decide +kernel) )) scalar047_03)

theorem coefficient_0146_0209 :
    rowColumnCheck integerGrams directData pair0146 209 = true :=
  row_decoded_column integerGrams directData pair0146 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0209 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0146 pair0209 2 15 3 14 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0146.permutations
    pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData pair0146 pair0209 146 209 72 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0146
    pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 14 15 8 1 20 23 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0823 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    14 3 15 64 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 14 2 64 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1008
    ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 3 2 8 1 33 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1019 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1350
    (by decide +kernel) )) scalar030_02)

theorem coefficient_0146_0267 :
    rowColumnCheck integerGrams directData pair0146 267 = true :=
  row_decoded_column integerGrams directData pair0146 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0267 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146
    pair0267 2 15 4 9 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0146.permutations pair_query0267.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0146 pair0267 146 267 72 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0146 pair_query0267 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 9 15 140 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 4 15 196 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 9 2 196 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0605
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 4 2 140 2 27 10 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )) scalar047_01)

theorem coefficient_0146_0328 :
    rowColumnCheck integerGrams directData pair0146 328 = true :=
  row_decoded_column integerGrams directData pair0146 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0328 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0146 pair0328 2 15 5 8 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0146.permutations
    pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData pair0146 pair0328 146 328 72 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0146
    pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 8 15 132 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0139 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    8 5 15 204 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0142 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 8 2 204 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1010
    ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 5 2 132 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1013 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0146_0392 :
    rowColumnCheck integerGrams directData pair0146 392 = true :=
  row_decoded_column integerGrams directData pair0146 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0392 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair0392 2 15 6 11 0 0 0 0 0 pair_query0146.permutations pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair0392 146 392 72 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    11 15 4 1 2 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 11 6 15 76 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 11 2 76 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 6 2 4 1 33 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_0451 :
    rowColumnCheck integerGrams directData pair0146 451 = true :=
  row_decoded_column integerGrams directData pair0146 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair0451 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair0451 2 15 7 10 0 0 0 0 0 pair_query0146.permutations pair_query0451.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair0451 146 451 72 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query0451 holo_map072 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    10 15 12 2 8 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 10 7 15 68 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 10 2 68 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 7 2 12 2 27 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_1008 :
    rowColumnCheck integerGrams directData pair0146 1008 = true :=
  row_decoded_column integerGrams directData pair0146 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair1008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair1008 2 15 17 22 0 0 0 0 0 pair_query0146.permutations pair_query1008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair1008 146 1008 72 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query1008 holo_map072 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17
    22 15 130 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 22 17 15 202 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 22 2 202 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1022 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 17 2 130 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query1141 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_1337 :
    rowColumnCheck integerGrams directData pair0146 1337 = true :=
  row_decoded_column integerGrams directData pair0146 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair1337 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair1337 2 15 24 29 0 0 0 0 0 pair_query0146.permutations pair_query1337.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair1337 146 1337 72 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query1337 holo_map072 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24
    29 15 162 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 24 15 234 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 29 2 234 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 24 2 162 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1610 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_1617 :
    rowColumnCheck integerGrams directData pair0146 1617 = true :=
  row_decoded_column integerGrams directData pair0146 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair1617 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair1617 2 15 31 36 0 0 0 0 0 pair_query0146.permutations pair_query1617.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair1617 146 1617 72 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query1617 holo_map072 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31
    36 15 160 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 31 15 232 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 36 2 232 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1036 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 31 2 160 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_1848 :
    rowColumnCheck integerGrams directData pair0146 1848 = true :=
  row_decoded_column integerGrams directData pair0146 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair1848 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair1848 2 15 38 43 0 0 0 0 0 pair_query0146.permutations pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair1848 146 1848 72 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38
    43 15 129 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 43 38 15 201 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 43 2 201 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1043 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 38 2 129 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query2548 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_2093 :
    rowColumnCheck integerGrams directData pair0146 2093 = true :=
  row_decoded_column integerGrams directData pair0146 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair2093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair2093 2 15 48 53 0 0 0 0 0 pair_query0146.permutations pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair2093 146 2093 72 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    53 15 145 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 48 15 217 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 53 2 217 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1053 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 48 2 145 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query3218 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0146_2238 :
    rowColumnCheck integerGrams directData pair0146 2238 = true :=
  row_decoded_column integerGrams directData pair0146 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0146 pair2238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0146 pair2238 2 15 58 63 0 0 0 0 0 pair_query0146.permutations pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0146 pair2238 146 2238 72 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0146 pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58
    63 15 144 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 58 15 216 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 63 2 216 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1063 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 58 2 144 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0147_0018 :
    rowColumnCheck integerGrams directData pair0147 18 = true :=
  row_decoded_column integerGrams directData pair0147 pair0018 18 pair_query0018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0018 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0147 pair0018 2 16 0 18 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0147.permutations
    pair_query0018.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair0018 147 18 138 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query0018 holo_map138 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 18 16 136 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 0 16 2 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0152 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 18 2 2 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 18 0 2 136 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1090 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) )) scalar030_05)

theorem coefficient_0147_0085 :
    rowColumnCheck integerGrams directData pair0147 85 = true :=
  row_decoded_column integerGrams directData pair0147 pair0085 85 pair_query0085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0147 pair0085 2 16 1 19 0 0 0 0 0 pair_query0147.permutations pair_query0085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0147 pair0085 147 85 138 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0147 pair_query0085 holo_map138 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    19 16 128 1 20 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 19 1 16 10 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 1 19 2 10 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1073 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 1 2 128 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )) scalar065_10)

theorem coefficient_0147_0147 :
    rowColumnCheck integerGrams directData pair0147 147 = true :=
  row_decoded_column integerGrams directData pair0147 pair0147 147 pair_query0147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0147 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0147
    pair0147 2 16 2 16 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0147.permutations pair_query0147.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0147 pair0147 147 147 138 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0147 pair_query0147 holo_map138 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 16 16 0 0 2 16 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 2 16 138 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0150 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 2 16 2 138 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1074 ordered_query1074
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 2 2 0 0 16 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1074 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0147_0212 :
    rowColumnCheck integerGrams directData pair0147 212 = true :=
  row_decoded_column integerGrams directData pair0147 pair0212 212 pair_query0212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0212 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0147 pair0212 2 16 3 17 0 0 0 0 0 pair_query0147.permutations pair_query0212.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0147 pair0212 147 212 138 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0147 pair_query0212 holo_map138 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    17 16 8 1 20 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 17 3 16 130 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query0217 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 3 17 2 130 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1075 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 3 2 8 1 4 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )) scalar065_10)

theorem coefficient_0147_0401 :
    rowColumnCheck integerGrams directData pair0147 401 = true :=
  row_decoded_column integerGrams directData pair0147 pair0401 401 pair_query0401.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0401 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0147 pair0401 2 16 6 20 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0147.permutations
    pair_query0401.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair0401 147 401 138 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query0401 holo_map138 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 20 16 4 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0140 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 6 16 142 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0154 ordered_query0418 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 6 20 2 142 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1078
    ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 6 2 4 1 4 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0172
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0147_0636 :
    rowColumnCheck integerGrams directData pair0147 636 = true :=
  row_decoded_column integerGrams directData pair0147 pair0636 636 pair_query0636.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0636 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0147 pair0636 2 16 10 21 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0147.permutations
    pair_query0636.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair0636 147 636 138 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query0636 holo_map138 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 21 16 68 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0144 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    21 10 16 206 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0155 ordered_query0686 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 10 21 2 206 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1082
    ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 10 2 68 1 4 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0172
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0147_0855 :
    rowColumnCheck integerGrams directData pair0147 855 = true :=
  row_decoded_column integerGrams directData pair0147 pair0855 855 pair_query0855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair0855 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0147 pair0855 2 16 14 22 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0147.permutations
    pair_query0855.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair0855 147 855 138 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query0855 holo_map138 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 22 16 64 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0148 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    22 14 16 202 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0156 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 14 22 2 202 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1086
    ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 14 2 64 1 4 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0172
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0147_1297 :
    rowColumnCheck integerGrams directData pair0147 1297 = true :=
  row_decoded_column integerGrams directData pair0147 pair1297 1297 pair_query1297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair1297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0147 pair1297 2 16 23 32 0 0 0 0 0 pair_query0147.permutations pair_query1297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0147 pair1297 147 1297 138 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0147 pair_query1297 holo_map138 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23
    32 16 170 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0157 ordered_query2160 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 23 16 32 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23 32 2 32 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 32 23 2 170 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1104 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0147_1341 :
    rowColumnCheck integerGrams directData pair0147 1341 = true :=
  row_decoded_column integerGrams directData pair0147 pair1341 1341 pair_query1341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair1341 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0147
    pair1341 2 16 24 33 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0147.permutations pair_query1341.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0147 pair1341 147 1341 138 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0147 pair_query1341 holo_map138
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24 33 16 162 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0158 ordered_query2227 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 33 24 16 40 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0167 ordered_query1624 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 24 33 2 40 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1096
    ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 33 24 2 162 2 20 19
    28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1105 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0147_1380 :
    rowColumnCheck integerGrams directData pair0147 1380 = true :=
  row_decoded_column integerGrams directData pair0147 pair1380 1380 pair_query1380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair1380 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0147 pair1380 2 16 25 30 0 0 0 0 0 pair_query0147.permutations pair_query1380.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0147 pair1380 147 1380 138 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0147 pair_query1380 holo_map138 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    30 16 34 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 30 25 16 168 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0164 ordered_query1691 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 25 30 2 168 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1097 ordered_query2012
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 30 25 2 34 1 20 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1102 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )) scalar065_10)

theorem coefficient_0147_1422 :
    rowColumnCheck integerGrams directData pair0147 1422 = true :=
  row_decoded_column integerGrams directData pair0147 pair1422 1422 pair_query1422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair1422 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0147 pair1422 2 16 26 31 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0147.permutations
    pair_query1422.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair1422 147 1422 138 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query1422 holo_map138 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 26 31 16 42 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0160 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    31 26 16 160 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0165 ordered_query1758 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 26 31 2 160 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1098 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 31 26 2 42 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1103 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0147_1877 :
    rowColumnCheck integerGrams directData pair0147 1877 = true :=
  row_decoded_column integerGrams directData pair0147 pair1877 1877 pair_query1877.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair1877 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0147 pair1877 2 16 39 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0147.permutations
    pair_query1877.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair1877 147 1877 138 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query1877 holo_map138 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 44 16 1 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0173 ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 44 39 16 139 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0178 ordered_query2629 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 39 44 2 139 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1111 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    44 39 2 1 1 7 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1116 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0292 (by decide +kernel) )) scalar063_03)

theorem coefficient_0147_2112 :
    rowColumnCheck integerGrams directData pair0147 2112 = true :=
  row_decoded_column integerGrams directData pair0147 pair2112 2112 pair_query2112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair2112 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0147 pair2112 2 16 49 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0147.permutations
    pair_query2112.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair2112 147 2112 138 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query2112 holo_map138 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 54 16 17 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0183 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 54 49 16 155 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0188 ordered_query3299 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 49 54 2 155 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1121 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    54 49 2 17 1 7 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0292 (by decide +kernel) )) scalar063_03)

theorem coefficient_0147_2247 :
    rowColumnCheck integerGrams directData pair0147 2247 = true :=
  row_decoded_column integerGrams directData pair0147 pair2247 2247 pair_query2247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0147 pair2247 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0147 pair2247 2 16 59 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0147.permutations
    pair_query2247.permutations (row_hnum_of_cached_queries integerGrams directData pair0147 pair2247 147 2247 138 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0147
    pair_query2247 holo_map138 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 64 16 16 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0193 ordered_query4304 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 64 59 16 154 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0198 ordered_query3969 First066Data.first066_mixed_map154
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 59 64 2 154 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1131 ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 59 2 16 1 7 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1136 ordered_query3955 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292 (by decide +kernel) )) scalar063_03)

theorem coefficient_0148_0019 :
    rowColumnCheck integerGrams directData pair0148 19 = true :=
  row_decoded_column integerGrams directData pair0148 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0019 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair0019 2 17 0 19 0 0 0 0 0 pair_query0148.permutations pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair0019 148 19 130 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    19 17 136 1 10 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 19 0 17 10 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 19 2 10 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1139 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 0 2 136 1 24 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_0084 :
    rowColumnCheck integerGrams directData pair0148 84 = true :=
  row_decoded_column integerGrams directData pair0148 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0084 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0148 pair0084 2 17 1 18 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0148.permutations
    pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData pair0148 pair0084 148 84 130 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0148 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 18 17 128 1 20 24 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0824 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 18 1 17 2 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0152 ordered_query0084 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 1 18 2 2 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1140 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 18 1 2 128 1 34 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1157 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) )) scalar030_02)

theorem coefficient_0148_0148 :
    rowColumnCheck integerGrams directData pair0148 148 = true :=
  row_decoded_column integerGrams directData pair0148 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0148 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0148 pair0148 2 17 2 17 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0148.permutations
    pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData pair0148 pair0148 148 148 130 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0148
    pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 17 17 0 0 2 17 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 17 2 17 130 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0151 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 17 2 130 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1141 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    17 2 2 0 0 17 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1156 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1141 (by decide +kernel) )) scalar047_03)

theorem coefficient_0148_0211 :
    rowColumnCheck integerGrams directData pair0148 211 = true :=
  row_decoded_column integerGrams directData pair0148 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair0211 2 17 3 16 0 0 0 0 0 pair_query0148.permutations pair_query0211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair0211 148 211 130 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query0211 holo_map130 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    16 17 8 1 20 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 16 3 17 138 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0150 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 16 2 138 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 3 2 8 1 14 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_0461 :
    rowColumnCheck integerGrams directData pair0148 461 = true :=
  row_decoded_column integerGrams directData pair0148 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0461 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair0461 2 17 7 20 0 0 0 0 0 pair_query0148.permutations pair_query0461.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair0461 148 461 130 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query0461 holo_map130 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    20 17 12 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 20 7 17 142 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0004
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 20 2 142 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1146 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 7 2 12 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_0692 :
    rowColumnCheck integerGrams directData pair0148 692 = true :=
  row_decoded_column integerGrams directData pair0148 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0692 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair0692 2 17 11 21 0 0 0 0 0 pair_query0148.permutations pair_query0692.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair0692 148 692 130 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query0692 holo_map130 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 21 17 76 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 21 11 17 206 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 21 2 206 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1150 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 11 2 76 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_0907 :
    rowColumnCheck integerGrams directData pair0148 907 = true :=
  row_decoded_column integerGrams directData pair0148 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair0907 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair0907 2 17 15 22 0 0 0 0 0 pair_query0148.permutations pair_query0907.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair0907 148 907 130 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query0907 holo_map130 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 22 17 72 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 22 15 17 202 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 22 2 202 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1154 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 15 2 72 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_1298 :
    rowColumnCheck integerGrams directData pair0148 1298 = true :=
  row_decoded_column integerGrams directData pair0148 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair1298 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0148 pair1298 2 17 23 33 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0148.permutations
    pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData pair0148 pair1298 148 1298 130 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0148
    pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 33 17 170 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0157 ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 23 17 40 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0167 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 23 33 2 40 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1162 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 33 23 2 170 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1172 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0148_1340 :
    rowColumnCheck integerGrams directData pair0148 1340 = true :=
  row_decoded_column integerGrams directData pair0148 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair1340 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair1340 2 17 24 32 0 0 0 0 0 pair_query0148.permutations pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair1340 148 1340 130 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 2 24 32 17 162 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 24 17 32 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 32 2 32 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 24 2 162 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1171 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_1381 :
    rowColumnCheck integerGrams directData pair0148 1381 = true :=
  row_decoded_column integerGrams directData pair0148 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair1381 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair1381 2 17 25 31 0 0 0 0 0 pair_query0148.permutations pair_query1381.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair1381 148 1381 130 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query1381 holo_map130 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 2 25 31 17 34 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31 25 17 160 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1692 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 25 31 2 160 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query1164 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 31
    25 2 34 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_0148_1421 :
    rowColumnCheck integerGrams directData pair0148 1421 = true :=
  row_decoded_column integerGrams directData pair0148 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair1421 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148
    pair1421 2 17 26 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0148.permutations pair_query1421.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0148 pair1421 148 1421 130 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0148 pair_query1421 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 26 30 17 42 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0160 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 26 17 168 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0164 ordered_query1759 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 26 30 2 168 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1165
    ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 30 26 2 42 2 21 19 28
    (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1169 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0148_1904 :
    rowColumnCheck integerGrams directData pair0148 1904 = true :=
  row_decoded_column integerGrams directData pair0148 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair1904 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair1904 2 17 40 44 0 0 0 0 0 pair_query0148.permutations pair_query1904.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair1904 148 1904 130 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query1904 holo_map130 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 44 17 9 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query2965 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 44 40 17 139 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query2697 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 40 44 2 139 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1179 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 40 2 9 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1183 ordered_query2682 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
