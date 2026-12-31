/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch003.coefficient_0520_0742
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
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

theorem coefficient_0520_0742 :
    rowColumnCheck integerGrams directData pair0520 742 = true :=
  row_decoded_column integerGrams directData pair0520 pair0742 742 pair_query0742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0742 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair0742 8 20 12 16 0 0 0 0 0 pair_query0520.permutations pair_query0742.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair0742 520 742 66 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0742 holo_map066 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    16 20 4 1 20 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 16 12 20 70 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 16 8 70 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 12 8 4 1 14 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_0797 :
    rowColumnCheck integerGrams directData pair0520 797 = true :=
  row_decoded_column integerGrams directData pair0520 pair0797 797 pair_query0797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0797 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair0797 8 20 13 17 0 0 0 0 0 pair_query0520.permutations pair_query0797.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair0797 520 797 66 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0797 holo_map066 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    17 20 12 2 20 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 17 13 20 78 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 17 8 78 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1353 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 13 8 12 2 11 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_0851 :
    rowColumnCheck integerGrams directData pair0520 851 = true :=
  row_decoded_column integerGrams directData pair0520 pair0851 851 pair_query0851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0851 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair0851 8 20 14 18 0 0 0 0 0 pair_query0520.permutations pair_query0851.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair0851 520 851 66 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0851 holo_map066 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    18 20 140 2 20 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 18 14 20 206 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 18 8 206 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1354 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 14 8 140 2 11 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_0904 :
    rowColumnCheck integerGrams directData pair0520 904 = true :=
  row_decoded_column integerGrams directData pair0520 pair0904 904 pair_query0904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0904 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair0904 8 20 15 19 0 0 0 0 0 pair_query0520.permutations pair_query0904.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair0904 520 904 66 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0904 holo_map066 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    19 20 132 2 20 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 19 15 20 198 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 19 8 198 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1355 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 15 8 132 2 11 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1359 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_1301 :
    rowColumnCheck integerGrams directData pair0520 1301 = true :=
  row_decoded_column integerGrams directData pair0520 pair1301 1301 pair_query1301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1301 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0520 pair1301 8 20 23 36 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0520.permutations
    pair_query1301.permutations (row_hnum_of_cached_queries integerGrams directData pair0520 pair1301 520 1301 66 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0520
    pair_query1301 holo_map066 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 36 20 102 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0559 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 23 20 36 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0572 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23 36 8 36 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1363 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 36 23 8 102 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1376 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0520_1466 :
    rowColumnCheck integerGrams directData pair0520 1466 = true :=
  row_decoded_column integerGrams directData pair0520 pair1466 1466 pair_query1466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1466 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair1466 8 20 27 35 0 0 0 0 0 pair_query0520.permutations pair_query1466.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair1466 520 1466 66 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1466 holo_map066 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    8 27 35 20 98 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 27 20 32 1 5 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 35 8 32 1 34 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 27 8 98 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1375 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_1504 :
    rowColumnCheck integerGrams directData pair0520 1504 = true :=
  row_decoded_column integerGrams directData pair0520 pair1504 1504 pair_query1504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1504 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair1504 8 20 28 34 0 0 0 0 0 pair_query0520.permutations pair_query1504.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair1504 520 1504 66 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1504 holo_map066 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    8 28 34 20 34 1 5 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 34 28 20 96 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 34 8 96 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 28 8 34 1 24 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1374 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_1538 :
    rowColumnCheck integerGrams directData pair0520 1538 = true :=
  row_decoded_column integerGrams directData pair0520 pair1538 1538 pair_query1538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1538 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520
    pair1538 8 20 29 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0520.permutations pair_query1538.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0520 pair1538 520 1538 66 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1538 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29 30 20 38 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0565 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 29 20 100 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0566 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 30 8 100 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1369
    ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30 29 8 38 2 21 19 28
    (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1370 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0520_1979 :
    rowColumnCheck integerGrams directData pair0520 1979 = true :=
  row_decoded_column integerGrams directData pair0520 pair1979 1979 pair_query1979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1979 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair1979 8 20 43 44 0 0 0 0 0 pair_query0520.permutations pair_query1979.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair1979 520 1979 66 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1979 holo_map066 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    43 44 20 5 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 44 43 20 71 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 43 44 8 71 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1383 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 43 8 5 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1384 ordered_query2889 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_2174 :
    rowColumnCheck integerGrams directData pair0520 2174 = true :=
  row_decoded_column integerGrams directData pair0520 pair2174 2174 pair_query2174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair2174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair2174 8 20 53 54 0 0 0 0 0 pair_query0520.permutations pair_query2174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair2174 520 2174 66 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query2174 holo_map066 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    53 54 20 21 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 54 53 20 87 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 53 54 8 87 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1393 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 53 8 21 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1394 ordered_query3559 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0520_2269 :
    rowColumnCheck integerGrams directData pair0520 2269 = true :=
  row_decoded_column integerGrams directData pair0520 pair2269 2269 pair_query2269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair2269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0520 pair2269 8 20 63 64 0 0 0 0 0 pair_query0520.permutations pair_query2269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0520 pair2269 520 2269 66 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0520 pair_query2269 holo_map066 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    63 64 20 20 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 64 63 20 86 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query4241 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 63 64 8 86 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1403 ordered_query4296
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64 63 8 20 2 5 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1404 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_0016 :
    rowColumnCheck integerGrams directData pair0521 16 = true :=
  row_decoded_column integerGrams directData pair0521 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0521 pair0016 8 21 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0521.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair0521 pair0016 521 16 2 1 5 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0521
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 16 21 68 1 10 4 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    16 0 21 70 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0552 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 16 8 70 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1407
    ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 0 8 68 1 14 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1423 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0560
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0521_0083 :
    rowColumnCheck integerGrams directData pair0521 83 = true :=
  row_decoded_column integerGrams directData pair0521 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0083 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521
    pair0083 8 21 1 17 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0521.permutations pair_query0083.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0521 pair0083 521 83 2 1 5 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0083 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 17 21 76 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 17 1 21 78 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0553 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 1 17 8 78 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1408 ordered_query1147 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 1 8 76 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_0521_0149 :
    rowColumnCheck integerGrams directData pair0521 149 = true :=
  row_decoded_column integerGrams directData pair0521 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0149 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521
    pair0149 8 21 2 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0521.permutations pair_query0149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0521 pair0149 521 149 2 1 5 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0149 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 18 21 204 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 18 2 21 206 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0554 ordered_query0155 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 2 18 8 206 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1409 ordered_query1214 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 2 8 204 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_0521_0214 :
    rowColumnCheck integerGrams directData pair0521 214 = true :=
  row_decoded_column integerGrams directData pair0521 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0214 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521
    pair0214 8 21 3 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0521.permutations pair_query0214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0521 pair0214 521 214 2 1 5 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0214 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 19 21 196 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 19 3 21 198 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0555 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 3 19 8 198 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1410 ordered_query1281 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 3 8 196 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_0521_0278 :
    rowColumnCheck integerGrams directData pair0521 278 = true :=
  row_decoded_column integerGrams directData pair0521 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0278 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0521 pair0278 8 21 4 20 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0521.permutations
    pair_query0278.permutations (row_hnum_of_cached_queries integerGrams directData pair0521 pair0278 521 278 2 1 5 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0521
    pair_query0278 holo_map002 holo_dim1 holo_nums1 entry_holo1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 20 21 64 1 20 34 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0540 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 20 4 21 66 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0556 ordered_query0289 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 20 8 66 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1411 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 20 4 8 64 1 24 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1427 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0990 (by decide +kernel) )) scalar057_01)

theorem coefficient_0521_0521 :
    rowColumnCheck integerGrams directData pair0521 521 = true :=
  row_decoded_column integerGrams directData pair0521 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0521 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0521 pair0521 8 21 8 21 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0521.permutations
    pair_query0521.permutations (row_hnum_of_cached_queries integerGrams directData pair0521 pair0521 521 521 2 1 5 5 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0521
    pair_query0521 holo_map002 holo_dim1 holo_nums1 entry_holo1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 21 21 0 0 8 21 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0557 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 21 8 21 2 1 5 5 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0557 ordered_query0557 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 21 8 2 1 15 15 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1415 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0615 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 21 8 8 0 0 21 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1428 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1415 (by decide +kernel) )) scalar057_06)

theorem coefficient_0521_0748 :
    rowColumnCheck integerGrams directData pair0521 748 = true :=
  row_decoded_column integerGrams directData pair0521 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0748 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0521 pair0748 8 21 12 22 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0521.permutations
    pair_query0748.permutations (row_hnum_of_cached_queries integerGrams directData pair0521 pair0748 521 748 2 1 5 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0521
    pair_query0748 holo_map002 holo_dim1 holo_nums1 entry_holo1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 22 21 4 1 20 34 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 12 21 6 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0558 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 12 22 8 6 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1419
    ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 12 8 4 1 24 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1429 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0990
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0521_1295 :
    rowColumnCheck integerGrams directData pair0521 1295 = true :=
  row_decoded_column integerGrams directData pair0521 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1295 8 21 23 30 0 0 0 0 0 pair_query0521.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1295 521 1295 2 1 5 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23
    30 21 102 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 30 23 21 100 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23 30 8 100 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query2018
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30 23 8 102 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1437 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1339 :
    rowColumnCheck integerGrams directData pair0521 1339 = true :=
  row_decoded_column integerGrams directData pair0521 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1339 8 21 24 31 0 0 0 0 0 pair_query0521.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1339 521 1339 2 1 5 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 24
    31 21 110 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 31 24 21 108 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24 31 8 108 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1431 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 31 24 8 110 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1438 ordered_query1616 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1382 :
    rowColumnCheck integerGrams directData pair0521 1382 = true :=
  row_decoded_column integerGrams directData pair0521 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1382 8 21 25 32 0 0 0 0 0 pair_query0521.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1382 521 1382 2 1 5 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25
    32 21 238 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 25 21 236 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 25 32 8 236 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1432 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 32 25 8 238 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1439 ordered_query1683 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1424 :
    rowColumnCheck integerGrams directData pair0521 1424 = true :=
  row_decoded_column integerGrams directData pair0521 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1424 8 21 26 33 0 0 0 0 0 pair_query0521.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1424 521 1424 2 1 5 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 26
    33 21 230 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 26 21 228 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 33 8 228 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1433 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 26 8 230 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1440 ordered_query1750 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1465 :
    rowColumnCheck integerGrams directData pair0521 1465 = true :=
  row_decoded_column integerGrams directData pair0521 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1465 8 21 27 34 0 0 0 0 0 pair_query0521.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1465 521 1465 2 1 5 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27
    34 21 98 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 27 21 96 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 34 8 96 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1434 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 34 27 8 98 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1441 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1505 :
    rowColumnCheck integerGrams directData pair0521 1505 = true :=
  row_decoded_column integerGrams directData pair0521 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1505 8 21 28 35 0 0 0 0 0 pair_query0521.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1505 521 1505 2 1 5 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28
    35 21 34 1 5 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 28 21 32 1 5 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 35 8 32 1 35 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 28 8 34 1 25 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1442 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1015 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1544 :
    rowColumnCheck integerGrams directData pair0521 1544 = true :=
  row_decoded_column integerGrams directData pair0521 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair1544 8 21 29 36 0 0 0 0 0 pair_query0521.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair1544 521 1544 2 1 5 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29
    36 21 38 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 29 21 36 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query1964 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 36 8 36 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1436 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 29 8 38 2 22 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1443 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_1820 :
    rowColumnCheck integerGrams directData pair0521 1820 = true :=
  row_decoded_column integerGrams directData pair0521 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1820 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521
    pair1820 8 21 37 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0521.permutations pair_query1820.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0521 pair1820 521 1820 2 1 5 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1820 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 44 21 69 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0573 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 44 37 21 71 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0580 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 37 44 8 71 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1444 ordered_query2956 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 37 8 69 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1451 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0521_2026 :
    rowColumnCheck integerGrams directData pair0521 2026 = true :=
  row_decoded_column integerGrams directData pair0521 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair2026 8 21 45 46 0 0 0 0 0 pair_query0521.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair2026 521 2026 2 1 5 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 45
    46 21 103 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 45 21 101 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 45 46 8 101 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1452 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 46 45 8 103 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1453 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_2075 :
    rowColumnCheck integerGrams directData pair0521 2075 = true :=
  row_decoded_column integerGrams directData pair0521 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2075 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521
    pair2075 8 21 47 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0521.permutations pair_query2075.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0521 pair2075 521 2075 2 1 5 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2075 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 54 21 85 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0583 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 54 47 21 87 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0590 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 47 54 8 87 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1454 ordered_query3626 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 47 8 85 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1461 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0521_2201 :
    rowColumnCheck integerGrams directData pair0521 2201 = true :=
  row_decoded_column integerGrams directData pair0521 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair2201 8 21 55 56 0 0 0 0 0 pair_query0521.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair2201 521 2201 2 1 5 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 55
    56 21 119 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 55 21 117 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query3706 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 55 56 8 117 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1462 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 56 55 8 119 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1463 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0521_2230 :
    rowColumnCheck integerGrams directData pair0521 2230 = true :=
  row_decoded_column integerGrams directData pair0521 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2230 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521
    pair2230 8 21 57 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0521.permutations pair_query2230.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0521 pair2230 521 2230 2 1 5 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2230 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 64 21 84 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0593 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 64
    57 21 86 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0600 ordered_query3840 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 57 64 8 86 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1464 ordered_query4296 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64
    57 8 84 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1471 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0521_2276 :
    rowColumnCheck integerGrams directData pair0521 2276 = true :=
  row_decoded_column integerGrams directData pair0521 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0521 pair2276 8 21 65 66 0 0 0 0 0 pair_query0521.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0521 pair2276 521 2276 2 1 5 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 65
    66 21 118 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 65 21 116 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 65 66 8 116 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1472 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 66 65 8 118 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1473 ordered_query4363 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_0020 :
    rowColumnCheck integerGrams directData pair0522 20 = true :=
  row_decoded_column integerGrams directData pair0522 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0020 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair0020 8 22 0 20 0 0 0 0 0 pair_query0522.permutations pair_query0020.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair0020 522 20 6 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0020 holo_map006 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 20 22
    68 1 10 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0424 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 20 0 22 66 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 0 20 8 66 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1474 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 0 8 68 1 34 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_0274 :
    rowColumnCheck integerGrams directData pair0522 274 = true :=
  row_decoded_column integerGrams directData pair0522 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair0274 8 22 4 16 0 0 0 0 0 pair_query0522.permutations pair_query0274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair0274 522 274 6 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0274 holo_map006 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 16
    22 64 1 20 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 16 4 22 70 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 4 16 8 70 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 4 8 64 1 14 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_0337 :
    rowColumnCheck integerGrams directData pair0522 337 = true :=
  row_decoded_column integerGrams directData pair0522 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0337 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair0337 8 22 5 17 0 0 0 0 0 pair_query0522.permutations pair_query0337.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair0337 522 337 6 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0337 holo_map006 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 17
    22 72 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 17 5 22 78 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 5 17 8 78 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1479 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 5 8 72 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_0399 :
    rowColumnCheck integerGrams directData pair0522 399 = true :=
  row_decoded_column integerGrams directData pair0522 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0399 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair0399 8 22 6 18 0 0 0 0 0 pair_query0522.permutations pair_query0399.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair0399 522 399 6 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0399 holo_map006 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 18
    22 200 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 18 6 22 206 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 18 8 206 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1480 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 6 8 200 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_0460 :
    rowColumnCheck integerGrams directData pair0522 460 = true :=
  row_decoded_column integerGrams directData pair0522 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair0460 8 22 7 19 0 0 0 0 0 pair_query0522.permutations pair_query0460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair0460 522 460 6 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0460 holo_map006 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 19
    22 192 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 19 7 22 198 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 19 8 198 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1481 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 7 8 192 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_0522 :
    rowColumnCheck integerGrams directData pair0522 522 = true :=
  row_decoded_column integerGrams directData pair0522 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0522 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0522 pair0522 8 22 8 22 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0522.permutations
    pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData pair0522 pair0522 522 522 6 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0522
    pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 22 22 0 0 8 22 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0558 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 22 8 22 6 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0558 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 22 8 6 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1482 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    22 8 8 0 0 22 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1496 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1482 (by decide +kernel) )) scalar047_03)

theorem coefficient_0522_0747 :
    rowColumnCheck integerGrams directData pair0522 747 = true :=
  row_decoded_column integerGrams directData pair0522 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0747 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0522 pair0747 8 22 12 21 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0522.permutations
    pair_query0747.permutations (row_hnum_of_cached_queries integerGrams directData pair0522 pair0747 522 747 6 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0522
    pair_query0747 holo_map006 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 21 22 4 1 20 24 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0824 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 12 22 2 1 5 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0557 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 21 8 2 1 16 15 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1486 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 21 12 8 4 1 34 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1495 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) )) scalar030_02)

theorem coefficient_0522_1299 :
    rowColumnCheck integerGrams directData pair0522 1299 = true :=
  row_decoded_column integerGrams directData pair0522 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1299 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522
    pair1299 8 22 23 34 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0522.permutations pair_query1299.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0522 pair1299 522 1299 6 2 8 10 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1299 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 34 22 102 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 34 23 22 96 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23 34 8 96 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1497
    ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 23 8 102 2 23 10
    28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1508 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0522_1461 :
    rowColumnCheck integerGrams directData pair0522 1461 = true :=
  row_decoded_column integerGrams directData pair0522 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1461 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0522 pair1461 8 22 27 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0522.permutations
    pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData pair0522 pair1461 522 1461 6 2 8 11 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0522
    pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27 30 22 98 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0563 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 30 27 22 100 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0566 ordered_query1831
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 30 8 100 2 27 10 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1501 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30 27 8 98 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1504
    ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0522_1506 :
    rowColumnCheck integerGrams directData pair0522 1506 = true :=
  row_decoded_column integerGrams directData pair0522 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1506 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair1506 8 22 28 36 0 0 0 0 0 pair_query0522.permutations pair_query1506.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair1506 522 1506 6 2 8 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1506 holo_map006 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28
    36 22 34 1 5 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 28 22 36 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 36 8 36 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1502 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36 28 8 34 1 26 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1510 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1055 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_1543 :
    rowColumnCheck integerGrams directData pair0522 1543 = true :=
  row_decoded_column integerGrams directData pair0522 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair1543 8 22 29 35 0 0 0 0 0 pair_query0522.permutations pair_query1543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair1543 522 1543 6 2 8 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1543 holo_map006 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29
    35 22 38 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 29 22 32 1 5 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29 35 8 32 1 36 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35 29 8 38 2 23 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1509 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_1930 :
    rowColumnCheck integerGrams directData pair0522 1930 = true :=
  row_decoded_column integerGrams directData pair0522 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1930 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair1930 8 22 41 44 0 0 0 0 0 pair_query0522.permutations pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair1930 522 1930 6 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41 44
    22 65 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 44 41 22 71 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0009
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 41 44 8 71 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1515 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 41 8 65 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1518 ordered_query2755 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_2145 :
    rowColumnCheck integerGrams directData pair0522 2145 = true :=
  row_decoded_column integerGrams directData pair0522 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair2145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair2145 8 22 51 54 0 0 0 0 0 pair_query0522.permutations pair_query2145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair2145 522 2145 6 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query2145 holo_map006 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51 54
    22 81 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 54 51 22 87 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0009
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 51 54 8 87 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1525 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 51 8 81 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1528 ordered_query3425 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0522_2260 :
    rowColumnCheck integerGrams directData pair0522 2260 = true :=
  row_decoded_column integerGrams directData pair0522 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair2260 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0522 pair2260 8 22 61 64 0 0 0 0 0 pair_query0522.permutations pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0522 pair2260 522 2260 6 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0522 pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 61 64
    22 80 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 64 61 22 86 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query4109 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 61 64 8 86 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1535 ordered_query4296
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 61 8 80 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1538 ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0523_0028 :
    rowColumnCheck integerGrams directData pair0523 28 = true :=
  row_decoded_column integerGrams directData pair0523 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0028 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0523 pair0028 8 23 0 28 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0523.permutations
    pair_query0028.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair0028 523 28 102 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query0028 holo_map102 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 28 23 68 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 0 23 34 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0564 ordered_query0023 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 28 8 34 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1541 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 28 0 8 68 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1569 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) )) scalar030_05)

theorem coefficient_0523_0287 :
    rowColumnCheck integerGrams directData pair0523 287 = true :=
  row_decoded_column integerGrams directData pair0523 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0287 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0523 pair0287 8 23 4 29 0 0 0 0 0 pair_query0523.permutations pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0523 pair0287 523 287 102 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4
    29 23 64 1 20 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 4 23 38 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query0291 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 4 29 8 38 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1545 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 4 8 64 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )) scalar065_10)

theorem coefficient_0523_0523 :
    rowColumnCheck integerGrams directData pair0523 523 = true :=
  row_decoded_column integerGrams directData pair0523 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0523 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0523
    pair0523 8 23 8 23 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0523.permutations pair_query0523.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0523 pair0523 523 523 102 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0523 holo_map102 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 23 23 0 0 8 23 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 8 23 102 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0559 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 8 23 8 102 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1549 ordered_query1549
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 8 8 0 0 23 8 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1564 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1549 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0523_0582 :
    rowColumnCheck integerGrams directData pair0523 582 = true :=
  row_decoded_column integerGrams directData pair0523 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0582 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0523 pair0582 8 23 9 24 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0523.permutations
    pair_query0582.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair0582 523 582 102 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query0582 holo_map102 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 24 23 8 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    24 9 23 110 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0560 ordered_query0626 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 9 24 8 110 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1550
    ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 9 8 8 1 5 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0212
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0523_0640 :
    rowColumnCheck integerGrams directData pair0523 640 = true :=
  row_decoded_column integerGrams directData pair0523 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0640 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0523 pair0640 8 23 10 25 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0523.permutations
    pair_query0640.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair0640 523 640 102 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query0640 holo_map102 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 25 23 136 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    25 10 23 238 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0561 ordered_query0693 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 10 25 8 238 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1551
    ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 10 8 136 1 5 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0212
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0523_0697 :
    rowColumnCheck integerGrams directData pair0523 697 = true :=
  row_decoded_column integerGrams directData pair0523 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0697 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0523 pair0697 8 23 11 26 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0523.permutations
    pair_query0697.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair0697 523 697 102 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query0697 holo_map102 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 26 23 128 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    26 11 23 230 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0562 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 26 8 230 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1552
    ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 11 8 128 1 5 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0212
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0523_0753 :
    rowColumnCheck integerGrams directData pair0523 753 = true :=
  row_decoded_column integerGrams directData pair0523 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0753 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0523 pair0753 8 23 12 27 0 0 0 0 0 pair_query0523.permutations pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0523 pair0753 523 753 102 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    12 27 23 4 1 20 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 12 23 98 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 12 27 8 98 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1553 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 12 8 4 1 5 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )) scalar065_10)

theorem coefficient_0523_0971 :
    rowColumnCheck integerGrams directData pair0523 971 = true :=
  row_decoded_column integerGrams directData pair0523 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0523 pair0971 8 23 16 35 0 0 0 0 0 pair_query0523.permutations pair_query0971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0523 pair0971 523 971 102 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0971 holo_map102 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    16 35 23 70 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query2368 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 16 23 32 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1095 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 35 8 32 1 20 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1557 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 35 16 8 70 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1576 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0523_1166 :
    rowColumnCheck integerGrams directData pair0523 1166 = true :=
  row_decoded_column integerGrams directData pair0523 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1166 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0523 pair1166 8 23 20 36 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0523.permutations
    pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair1166 523 1166 102 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20 36 23 66 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0556 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 20 23 36 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0572 ordered_query1363 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20 36 8 36 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1561 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 36 20 8 66 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1577 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0523_1206 :
    rowColumnCheck integerGrams directData pair0523 1206 = true :=
  row_decoded_column integerGrams directData pair0523 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0523 pair1206 8 23 21 30 0 0 0 0 0 pair_query0523.permutations pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0523 pair1206 523 1206 102 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0523 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 30 23 2 1 5 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 30 21 23 100 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query1430 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21 30 8 100 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1562 ordered_query2018
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 21 8 2 1 20 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1571 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )) scalar065_10)

theorem coefficient_0523_1255 :
    rowColumnCheck integerGrams directData pair0523 1255 = true :=
  row_decoded_column integerGrams directData pair0523 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1255 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0523
    pair1255 8 23 22 34 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0523.permutations pair_query1255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0523 pair1255 523 1255 102 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0523 pair_query1255 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 34 23 6 2 8 25 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0558 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 34 22 23 96 2 8 25 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 34 8 96 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1563
    ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 34 22 8 6 2 20 19 28
    1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1575 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0523_1956 :
    rowColumnCheck integerGrams directData pair0523 1956 = true :=
  row_decoded_column integerGrams directData pair0523 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1956 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0523 pair1956 8 23 42 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0523.permutations
    pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair1956 523 1956 102 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 45 23 1 1 5 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0578 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 45 42 23 103 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0581 ordered_query2837 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 42 45 8 103 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1583 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    45 42 8 1 1 8 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1586 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0335 (by decide +kernel) )) scalar063_03)

theorem coefficient_0523_2161 :
    rowColumnCheck integerGrams directData pair0523 2161 = true :=
  row_decoded_column integerGrams directData pair0523 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair2161 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0523 pair2161 8 23 52 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0523.permutations
    pair_query2161.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair2161 523 2161 102 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query2161 holo_map102 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 55 23 17 1 5 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0588 ordered_query3708 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 55 52 23 119 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0591 ordered_query3507 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 52 55 8 119 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1593 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    55 52 8 17 1 8 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0335 (by decide +kernel) )) scalar063_03)

theorem coefficient_0523_2266 :
    rowColumnCheck integerGrams directData pair0523 2266 = true :=
  row_decoded_column integerGrams directData pair0523 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair2266 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0523 pair2266 8 23 62 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0523.permutations
    pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData pair0523 pair2266 523 2266 102 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0523
    pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 65 23 16 1 5 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0598 ordered_query4378 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 65 62 23 118 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0601 ordered_query4177 First066Data.first066_mixed_map118
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 62 65 8 118 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1603 ordered_query4363 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 65 62 8 16 1 8 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1606 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0335 (by decide +kernel) )) scalar063_03)

theorem coefficient_0524_0094 :
    rowColumnCheck integerGrams directData pair0524 94 = true :=
  row_decoded_column integerGrams directData pair0524 pair0094 94 pair_query0094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0094 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524
    pair0094 8 24 1 28 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0524.permutations pair_query0094.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0524 pair0094 524 94 110 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0094 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 28 24 76 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 1 24 34 1 5 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0564 ordered_query0091 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 28 8 34 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1609
    ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 1 8 76 2 3 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0524_0349 :
    rowColumnCheck integerGrams directData pair0524 349 = true :=
  row_decoded_column integerGrams directData pair0524 pair0349 349 pair_query0349.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0349 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524 pair0349 8 24 5 29 0 0 0 0 0 pair_query0524.permutations pair_query0349.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0524 pair0349 524 349 110 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0349 holo_map110 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5
    29 24 72 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 5 24 38 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 5 29 8 38 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1613 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 5 8 72 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0524_0524 :
    rowColumnCheck integerGrams directData pair0524 524 = true :=
  row_decoded_column integerGrams directData pair0524 pair0524 524 pair_query0524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0524 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0524 pair0524 8 24 8 24 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0524.permutations
    pair_query0524.permutations (row_hnum_of_cached_queries integerGrams directData pair0524 pair0524 524 524 110 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0524
    pair_query0524 holo_map110 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 24 24 0 0 8 24 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0560 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 24 8 24 110 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0560 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 24 8 110 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1616 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    24 8 8 0 0 24 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1632 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1616 (by decide +kernel) )) scalar030_06)

theorem coefficient_0524_0581 :
    rowColumnCheck integerGrams directData pair0524 581 = true :=
  row_decoded_column integerGrams directData pair0524 pair0581 581 pair_query0581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0581 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524
    pair0581 8 24 9 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0524.permutations pair_query0581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0524 pair0581 524 581 110 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0581 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 23 24 8 1 2 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0545
    ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 9 24 102 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0559 ordered_query0627 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 24 9 23 8 102 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1617 ordered_query1549 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 9 8 8 1 15 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1631 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) )) scalar030_03)

theorem coefficient_0524_0641 :
    rowColumnCheck integerGrams directData pair0524 641 = true :=
  row_decoded_column integerGrams directData pair0524 pair0641 641 pair_query0641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0641 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524 pair0641 8 24 10 26 0 0 0 0 0 pair_query0524.permutations pair_query0641.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0524 pair0641 524 641 110 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0641 holo_map110 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 26
    24 136 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 26 10 24 230 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 26 8 230 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1618 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 10 8 136 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0524_0696 :
    rowColumnCheck integerGrams directData pair0524 696 = true :=
  row_decoded_column integerGrams directData pair0524 pair0696 696 pair_query0696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0696 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524 pair0696 8 24 11 25 0 0 0 0 0 pair_query0524.permutations pair_query0696.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0524 pair0696 524 696 110 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0696 holo_map110 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 25
    24 128 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 25 11 24 238 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 25 8 238 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1619 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 11 8 128 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0524_0807 :
    rowColumnCheck integerGrams directData pair0524 807 = true :=
  row_decoded_column integerGrams directData pair0524 pair0807 807 pair_query0807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0807 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524 pair0807 8 24 13 27 0 0 0 0 0 pair_query0524.permutations pair_query0807.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0524 pair0807 524 807 110 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0807 holo_map110 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    27 24 12 2 20 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 13 24 98 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 27 8 98 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1621 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 13 8 12 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0524_1021 :
    rowColumnCheck integerGrams directData pair0524 1021 = true :=
  row_decoded_column integerGrams directData pair0524 pair1021 1021 pair_query1021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair1021 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524 pair1021 8 24 17 35 0 0 0 0 0 pair_query0524.permutations pair_query1021.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0524 pair1021 524 1021 110 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0524 pair_query1021 holo_map110 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 35 24 78 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 17 24 32 1 5 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 35 8 32 1 21 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1625 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 35 17 8 78 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1643 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0524_1207 :
    rowColumnCheck integerGrams directData pair0524 1207 = true :=
  row_decoded_column integerGrams directData pair0524 pair1207 1207 pair_query1207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair1207 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0524 pair1207 8 24 21 31 0 0 0 0 0 pair_query0524.permutations pair_query1207.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0524 pair1207 524 1207 110 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0524 pair_query1207 holo_map110 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 31 24 2 1 5 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 31 21 24 108 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query1431 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 31 8 108 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1629 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 21 8 2 1 21 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1639 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) )) scalar065_10)

theorem coefficient_0525_0159 :
    rowColumnCheck integerGrams directData pair0525 159 = true :=
  row_decoded_column integerGrams directData pair0525 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0159 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525
    pair0159 8 25 2 28 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0525.permutations pair_query0159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0525 pair0159 525 159 238 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0159 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 28 25 204 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 2 25 34 1 5 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0564 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 28 8 34 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1677
    ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 2 8 204 2 3 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0525_0410 :
    rowColumnCheck integerGrams directData pair0525 410 = true :=
  row_decoded_column integerGrams directData pair0525 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0410 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525 pair0410 8 25 6 29 0 0 0 0 0 pair_query0525.permutations pair_query0410.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0525 pair0410 525 410 238 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0410 holo_map238 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6
    29 25 200 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 6 25 38 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 29 8 38 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1681 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 6 8 200 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0525_0525 :
    rowColumnCheck integerGrams directData pair0525 525 = true :=
  row_decoded_column integerGrams directData pair0525 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0525 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0525 pair0525 8 25 8 25 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0525.permutations
    pair_query0525.permutations (row_hnum_of_cached_queries integerGrams directData pair0525 pair0525 525 525 238 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0525
    pair_query0525 holo_map238 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 25 25 0 0 8 25 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0561 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 25 8 25 238 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0561 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 25 8 238 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1683 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    25 8 8 0 0 25 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1700 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1683 (by decide +kernel) )) scalar030_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
