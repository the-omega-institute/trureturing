/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch011.coefficient_0189_0733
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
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

theorem coefficient_0189_0733 :
    rowColumnCheck integerGrams directData pair0189 733 = true :=
  row_decoded_column integerGrams directData pair0189 pair0733 733 pair_query0733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0733 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair0733 2 58 11 62 0 0 0 0 0 pair_query0189.permutations pair_query0733.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair0733 189 733 144 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0733 holo_map144 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 62 58 76 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 11 58 220 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 62 2 220 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3897 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 11 2 76 2 7 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3948 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_0948 :
    rowColumnCheck integerGrams directData pair0189 948 = true :=
  row_decoded_column integerGrams directData pair0189 pair0948 948 pair_query0948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0948 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair0948 2 58 15 63 0 0 0 0 0 pair_query0189.permutations pair_query0948.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair0948 189 948 144 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0948 holo_map144 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 63 58 72 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 15 58 216 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 63 2 216 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3901 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 15 2 72 2 7 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3949 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_1147 :
    rowColumnCheck integerGrams directData pair0189 1147 = true :=
  row_decoded_column integerGrams directData pair0189 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1147 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair1147 2 58 19 64 0 0 0 0 0 pair_query0189.permutations pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair1147 189 1147 144 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 64 58 10 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 19 58 154 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query1331 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 19 64 2 154 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3905 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 19 2 10 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3950 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_1456 :
    rowColumnCheck integerGrams directData pair0189 1456 = true :=
  row_decoded_column integerGrams directData pair0189 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair1456 2 58 26 65 0 0 0 0 0 pair_query0189.permutations pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair1456 189 1456 144 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 65 58 42 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 26 58 186 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query1800 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 26 65 2 186 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3912 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 26 2 42 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3951 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_1716 :
    rowColumnCheck integerGrams directData pair0189 1716 = true :=
  row_decoded_column integerGrams directData pair0189 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1716 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair1716 2 58 33 66 0 0 0 0 0 pair_query0189.permutations pair_query1716.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair1716 189 1716 144 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1716 holo_map144 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 66 58 40 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 33 58 184 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query2269 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 33 66 2 184 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3919 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 66 33 2 40 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3952 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_1826 :
    rowColumnCheck integerGrams directData pair0189 1826 = true :=
  row_decoded_column integerGrams directData pair0189 pair1826 1826 pair_query1826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1826 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0189 pair1826 2 58 37 50 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0189.permutations
    pair_query1826.permutations (row_hnum_of_cached_queries integerGrams directData pair0189 pair1826 189 1826 144 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0189
    pair_query1826 holo_map144 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 50 58 137 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0171 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 37 58 25 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0184 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 50 2 25 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3923
    ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 50 37 2 137 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3936 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0189_1854 :
    rowColumnCheck integerGrams directData pair0189 1854 = true :=
  row_decoded_column integerGrams directData pair0189 pair1854 1854 pair_query1854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1854 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair1854 2 58 38 49 0 0 0 0 0 pair_query0189.permutations pair_query1854.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair1854 189 1854 144 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1854 holo_map144 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    38 49 58 129 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query3341 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 38 58 17 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 49 2 17 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 49 38 2 129 2 27 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3935 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_1881 :
    rowColumnCheck integerGrams directData pair0189 1881 = true :=
  row_decoded_column integerGrams directData pair0189 pair1881 1881 pair_query1881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1881 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair1881 2 58 39 48 0 0 0 0 0 pair_query0189.permutations pair_query1881.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair1881 189 1881 144 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1881 holo_map144 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 48 58 1 1 2 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 39 58 145 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 39 48 2 145 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3925 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 39 2 1 1 31 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3934 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_1907 :
    rowColumnCheck integerGrams directData pair0189 1907 = true :=
  row_decoded_column integerGrams directData pair0189 pair1907 1907 pair_query1907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1907 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189
    pair1907 2 58 40 47 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0189.permutations pair_query1907.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0189 pair1907 189 1907 144 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1907
    holo_map144 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 40 47 58 9 2 8 20 28 1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0174 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 40 58 153 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0181 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 47 2 153 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3926 ordered_query3151 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 40 2 9 2 25 19 28 1 1 34242231940427512342629963675
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3933 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) )) scalar030_01)

theorem coefficient_0190_0057 :
    rowColumnCheck integerGrams directData pair0190 57 = true :=
  row_decoded_column integerGrams directData pair0190 pair0057 57 pair_query0057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0057 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0190 pair0057 2 59 0 57 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0190.permutations
    pair_query0057.permutations (row_hnum_of_cached_queries integerGrams directData pair0190 pair0057 190 57 16 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0190
    pair_query0057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 57 59 136 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    57 0 59 152 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0191 ordered_query0059 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 0 57 2 152 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query3953 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 57 0 2 136 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4010 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_0190_0124 :
    rowColumnCheck integerGrams directData pair0190 124 = true :=
  row_decoded_column integerGrams directData pair0190 pair0124 124 pair_query0124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0124 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0190 pair0124 2 59 1 58 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0190.permutations
    pair_query0124.permutations (row_hnum_of_cached_queries integerGrams directData pair0190 pair0124 190 124 16 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0190
    pair_query0124 holo_map016 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 58 59 128 1 20 39 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 1 59 144 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0192 ordered_query0126
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 1 58 2 144 2 18 19 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3954 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 1 2 128 1 29 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4011
    ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_0190_0190 :
    rowColumnCheck integerGrams directData pair0190 190 = true :=
  row_decoded_column integerGrams directData pair0190 pair0190 190 pair_query0190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0190 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0190 pair0190 2 59 2 59 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0190.permutations
    pair_query0190.permutations (row_hnum_of_cached_queries integerGrams directData pair0190 pair0190 190 190 16 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0190
    pair_query0190 holo_map016 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 59 59 0 0 2 59 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0193 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 59 2 59 16 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0193 ordered_query0193 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 59 2 16 1 12 12 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3955 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 59 2 2 0 0 59 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4012 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3955 (by decide +kernel) )) scalar057_06)

theorem coefficient_0190_0255 :
    rowColumnCheck integerGrams directData pair0190 255 = true :=
  row_decoded_column integerGrams directData pair0190 pair0255 255 pair_query0255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0255 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0190 pair0255 2 59 3 60 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0190.permutations
    pair_query0255.permutations (row_hnum_of_cached_queries integerGrams directData pair0190 pair0255 190 255 16 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0190
    pair_query0255 holo_map016 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 60 59 8 1 20 39 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 3 59 24 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0194 ordered_query0260 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 3 60 2 24 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query3956 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 60 3 2 8 1 29 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4013 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_0190_0319 :
    rowColumnCheck integerGrams directData pair0190 319 = true :=
  row_decoded_column integerGrams directData pair0190 pair0319 319 pair_query0319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0319 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190
    pair0319 2 59 4 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0190.permutations pair_query0319.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0190 pair0319 190 319 16 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0319 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 61 59 140 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 61 4 59 156 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0195 ordered_query0327 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 59 4 61 2 156 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3957 ordered_query4089 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 4 2 140 2 7 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4014 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0190_0562 :
    rowColumnCheck integerGrams directData pair0190 562 = true :=
  row_decoded_column integerGrams directData pair0190 pair0562 562 pair_query0562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0562 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190
    pair0562 2 59 8 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0190.permutations pair_query0562.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0190 pair0562 190 562 16 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0562 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 62 59 204 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 62 8 59 220 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0196 ordered_query0595 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 59 8 62 2 220 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3961 ordered_query4156 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 8 2 204 2 7 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4015 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0190_0789 :
    rowColumnCheck integerGrams directData pair0190 789 = true :=
  row_decoded_column integerGrams directData pair0190 pair0789 789 pair_query0789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0789 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190
    pair0789 2 59 12 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0190.permutations pair_query0789.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0190 pair0789 190 789 16 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0789 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 63 59 200 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 63 12 59 216 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0197 ordered_query0863 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 59 12 63 2 216 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3965 ordered_query4223 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 12 2 200 2 7 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4016 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0190_1000 :
    rowColumnCheck integerGrams directData pair0190 1000 = true :=
  row_decoded_column integerGrams directData pair0190 pair1000 1000 pair_query1000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1000 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190
    pair1000 2 59 16 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0190.permutations pair_query1000.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0190 pair1000 190 1000 16 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1000 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 64 59 138 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 64 16 59 154 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0198 ordered_query1131 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 16 64 2 154 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3969
    ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 16 2 138 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4017 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0190_1330 :
    rowColumnCheck integerGrams directData pair0190 1330 = true :=
  row_decoded_column integerGrams directData pair0190 pair1330 1330 pair_query1330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1330 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190
    pair1330 2 59 23 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0190.permutations pair_query1330.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0190 pair1330 190 1330 16 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1330 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 65 59 170 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 65 23 59 186 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0199 ordered_query1600 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 23 65 2 186 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3976
    ordered_query4357 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 65 23 2 170 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4018 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0190_1611 :
    rowColumnCheck integerGrams directData pair0190 1611 = true :=
  row_decoded_column integerGrams directData pair0190 pair1611 1611 pair_query1611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1611 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190
    pair1611 2 59 30 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0190.permutations pair_query1611.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0190 pair1611 190 1611 16 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1611 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 66 59 168 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 66
    30 59 184 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0200 ordered_query2069 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 30 66 2 184 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3983 ordered_query4424 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 66
    30 2 168 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4019 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0190_1823 :
    rowColumnCheck integerGrams directData pair0190 1823 = true :=
  row_decoded_column integerGrams directData pair0190 pair1823 1823 pair_query1823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1823 2 59 37 47 0 0 0 0 0 pair_query0190.permutations pair_query1823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1823 190 1823 16 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1823 holo_map016 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    37 47 59 137 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0171 ordered_query3208 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 47 37 59 153 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0181 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 47 2 153 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3990 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 47 37 2 137 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4000 ordered_query2481 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_1853 :
    rowColumnCheck integerGrams directData pair0190 1853 = true :=
  row_decoded_column integerGrams directData pair0190 pair1853 1853 pair_query1853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1853 2 59 38 48 0 0 0 0 0 pair_query0190.permutations pair_query1853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1853 190 1853 16 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1853 holo_map016 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    38 48 59 129 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query3275 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 38 59 145 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 48 2 145 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3991 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 48 38 2 129 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4001 ordered_query2548
    mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_1882 :
    rowColumnCheck integerGrams directData pair0190 1882 = true :=
  row_decoded_column integerGrams directData pair0190 pair1882 1882 pair_query1882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1882 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1882 2 59 39 49 0 0 0 0 0 pair_query0190.permutations pair_query1882.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1882 190 1882 16 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1882 holo_map016 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 49 59 1 1 2 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 39 59 17 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 49 2 17 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 39 2 1 1 32 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4002 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_1910 :
    rowColumnCheck integerGrams directData pair0190 1910 = true :=
  row_decoded_column integerGrams directData pair0190 pair1910 1910 pair_query1910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1910 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1910 2 59 40 50 0 0 0 0 0 pair_query0190.permutations pair_query1910.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1910 190 1910 16 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1910 holo_map016 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 50 59 9 2 8 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query3409 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 40 59 25 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 40 50 2 25 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3993 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 50 40 2 9 2 26 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4003 ordered_query2682 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_1937 :
    rowColumnCheck integerGrams directData pair0190 1937 = true :=
  row_decoded_column integerGrams directData pair0190 pair1937 1937 pair_query1937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1937 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1937 2 59 41 51 0 0 0 0 0 pair_query0190.permutations pair_query1937.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1937 190 1937 16 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1937 holo_map016 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 51 59 141 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query3476 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 41 59 157 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 51 2 157 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3994 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 51 41 2 141 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4004 ordered_query2749 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_1963 :
    rowColumnCheck integerGrams directData pair0190 1963 = true :=
  row_decoded_column integerGrams directData pair0190 pair1963 1963 pair_query1963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1963 2 59 42 52 0 0 0 0 0 pair_query0190.permutations pair_query1963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1963 190 1963 16 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1963 holo_map016 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    42 52 59 205 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query3543 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 42 59 221 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 52 2 221 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3995 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 52 42 2 205 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4005 ordered_query2816 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_1988 :
    rowColumnCheck integerGrams directData pair0190 1988 = true :=
  row_decoded_column integerGrams directData pair0190 pair1988 1988 pair_query1988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1988 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair1988 2 59 43 53 0 0 0 0 0 pair_query0190.permutations pair_query1988.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair1988 190 1988 16 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1988 holo_map016 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    43 53 59 201 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query3610 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 43 59 217 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 53 2 217 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3996 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 53 43 2 201 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4006 ordered_query2883 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_2012 :
    rowColumnCheck integerGrams directData pair0190 2012 = true :=
  row_decoded_column integerGrams directData pair0190 pair2012 2012 pair_query2012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair2012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair2012 2 59 44 54 0 0 0 0 0 pair_query0190.permutations pair_query2012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair2012 190 2012 16 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query2012 holo_map016 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    44 54 59 139 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query3677 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 44 59 155 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3007 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 44 54 2 155 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3997 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 54 44 2 139 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4007 ordered_query2950 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_2035 :
    rowColumnCheck integerGrams directData pair0190 2035 = true :=
  row_decoded_column integerGrams directData pair0190 pair2035 2035 pair_query2035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair2035 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair2035 2 59 45 55 0 0 0 0 0 pair_query0190.permutations pair_query2035.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair2035 190 2035 16 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query2035 holo_map016 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    45 55 59 171 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query3744 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 45 59 187 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3074 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 45 55 2 187 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3998 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 55 45 2 171 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4008 ordered_query3017 mixed_map171
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0190_2057 :
    rowColumnCheck integerGrams directData pair0190 2057 = true :=
  row_decoded_column integerGrams directData pair0190 pair2057 2057 pair_query2057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair2057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0190 pair2057 2 59 46 56 0 0 0 0 0 pair_query0190.permutations pair_query2057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0190 pair2057 190 2057 16 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0190 pair_query2057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    46 56 59 169 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query3811 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 46 59 185 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3141 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 46 56 2 185 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3999 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 56 46 2 169 3 16 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4009 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_0058 :
    rowColumnCheck integerGrams directData pair0191 58 = true :=
  row_decoded_column integerGrams directData pair0191 pair0058 58 pair_query0058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair0058 2 60 0 58 0 0 0 0 0 pair_query0191.permutations pair_query0058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair0058 191 58 24 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0058 holo_map024 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 58
    60 136 1 10 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 0 60 144 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query0060 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 0 58 2 144 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4020 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 0 2 136 1 39 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4078 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1560 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_0123 :
    rowColumnCheck integerGrams directData pair0191 123 = true :=
  row_decoded_column integerGrams directData pair0191 pair0123 123 pair_query0123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0123 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair0123 2 60 1 57 0 0 0 0 0 pair_query0191.permutations pair_query0123.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair0123 191 123 24 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0123 holo_map024 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 57
    60 128 1 20 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0809 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 57 1 60 152 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0191 ordered_query0127 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 1 57 2 152 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4021 ordered_query3821
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 1 2 128 1 19 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4077 ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0790 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_0191 :
    rowColumnCheck integerGrams directData pair0191 191 = true :=
  row_decoded_column integerGrams directData pair0191 pair0191 191 pair_query0191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0191 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0191 pair0191 2 60 2 60 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0191.permutations
    pair_query0191.permutations (row_hnum_of_cached_queries integerGrams directData pair0191 pair0191 191 191 24 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0191
    pair_query0191 holo_map024 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 60 60 0 0 2 60 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 60 2 60 24 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0194 ordered_query0194 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 2 60 2 24 2 19 19 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4022 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 60 2 2 0 0 60 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4080 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4022 (by decide +kernel) )) scalar047_03)

theorem coefficient_0191_0254 :
    rowColumnCheck integerGrams directData pair0191 254 = true :=
  row_decoded_column integerGrams directData pair0191 pair0254 254 pair_query0254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0254 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0191 pair0254 2 60 3 59 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0191.permutations
    pair_query0254.permutations (row_hnum_of_cached_queries integerGrams directData pair0191 pair0254 191 254 24 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0191
    pair_query0254 holo_map024 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 59 60 8 1 20 29 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0829 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    59 3 60 16 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0193 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 59 2 16 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query4023 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 59 3 2 8 1 39 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4079 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1590 (by decide +kernel) )) scalar030_02)

theorem coefficient_0191_0381 :
    rowColumnCheck integerGrams directData pair0191 381 = true :=
  row_decoded_column integerGrams directData pair0191 pair0381 381 pair_query0381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0381 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair0381 2 60 5 61 0 0 0 0 0 pair_query0191.permutations pair_query0381.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair0381 191 381 24 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0381 holo_map024 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 61
    60 132 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 5 60 156 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query0395 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 5 61 2 156 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4025 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 5 2 132 2 7 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4081 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_0620 :
    rowColumnCheck integerGrams directData pair0191 620 = true :=
  row_decoded_column integerGrams directData pair0191 pair0620 620 pair_query0620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0620 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair0620 2 60 9 62 0 0 0 0 0 pair_query0191.permutations pair_query0620.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair0620 191 620 24 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0620 holo_map024 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 62
    60 196 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 9 60 220 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query0663 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 9 62 2 220 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4029 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 9 2 196 2 7 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4082 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_0843 :
    rowColumnCheck integerGrams directData pair0191 843 = true :=
  row_decoded_column integerGrams directData pair0191 pair0843 843 pair_query0843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0843 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair0843 2 60 13 63 0 0 0 0 0 pair_query0191.permutations pair_query0843.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair0843 191 843 24 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0843 holo_map024 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 63
    60 192 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 13 60 216 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query0931 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 63 2 216 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4033 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 13 2 192 2 7 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4083 ordered_query0873 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_1050 :
    rowColumnCheck integerGrams directData pair0191 1050 = true :=
  row_decoded_column integerGrams directData pair0191 pair1050 1050 pair_query1050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair1050 2 60 17 64 0 0 0 0 0 pair_query0191.permutations pair_query1050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair1050 191 1050 24 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1050 holo_map024 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17
    64 60 130 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 17 60 154 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query1199 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 17 64 2 154 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4037 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 17 2 130 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4084 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_1373 :
    rowColumnCheck integerGrams directData pair0191 1373 = true :=
  row_decoded_column integerGrams directData pair0191 pair1373 1373 pair_query1373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1373 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair1373 2 60 24 65 0 0 0 0 0 pair_query0191.permutations pair_query1373.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair1373 191 1373 24 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1373 holo_map024 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24
    65 60 162 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 24 60 186 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query1668 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 24 65 2 186 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4044 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 24 2 162 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4085 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_1647 :
    rowColumnCheck integerGrams directData pair0191 1647 = true :=
  row_decoded_column integerGrams directData pair0191 pair1647 1647 pair_query1647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1647 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair1647 2 60 31 66 0 0 0 0 0 pair_query0191.permutations pair_query1647.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair1647 191 1647 24 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1647 holo_map024 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31
    66 60 160 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 31 60 184 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query2137 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 31 66 2 184 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4051 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 66 31 2 160 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4086 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_1824 :
    rowColumnCheck integerGrams directData pair0191 1824 = true :=
  row_decoded_column integerGrams directData pair0191 pair1824 1824 pair_query1824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1824 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191
    pair1824 2 60 37 48 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0191.permutations pair_query1824.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0191 pair1824 191 1824 24 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1824 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 48 60 137 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48 37 60 145 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0182 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 48 2 145 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4057 ordered_query3218
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 37 2 137 2 27 10 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4068 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )) scalar047_01)

theorem coefficient_0191_1852 :
    rowColumnCheck integerGrams directData pair0191 1852 = true :=
  row_decoded_column integerGrams directData pair0191 pair1852 1852 pair_query1852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1852 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0191 pair1852 2 60 38 47 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0191.permutations
    pair_query1852.permutations (row_hnum_of_cached_queries integerGrams directData pair0191 pair1852 191 1852 24 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0191
    pair_query1852 holo_map024 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38 47 60 129 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0172 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    47 38 60 153 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0181 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 47 2 153 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4058
    ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 38 2 129 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4067 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0191_1883 :
    rowColumnCheck integerGrams directData pair0191 1883 = true :=
  row_decoded_column integerGrams directData pair0191 pair1883 1883 pair_query1883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1883 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair1883 2 60 39 50 0 0 0 0 0 pair_query0191.permutations pair_query1883.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair1883 191 1883 24 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1883 holo_map024 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 50 60 1 1 2 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 39 60 25 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 50 2 25 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4059 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 39 2 1 1 33 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4070 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0191_1909 :
    rowColumnCheck integerGrams directData pair0191 1909 = true :=
  row_decoded_column integerGrams directData pair0191 pair1909 1909 pair_query1909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1909 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0191 pair1909 2 60 40 49 0 0 0 0 0 pair_query0191.permutations pair_query1909.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0191 pair1909 191 1909 24 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1909 holo_map024 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 49 60 9 2 8 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 40 60 17 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 49 2 17 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 49 40 2 9 2 27 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4069 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0192_0192 :
    rowColumnCheck integerGrams directData pair0192 192 = true :=
  row_decoded_column integerGrams directData pair0192 pair0192 192 pair_query0192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0192 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0192 pair0192 2 61 2 61 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0192.permutations
    pair_query0192.permutations (row_hnum_of_cached_queries integerGrams directData pair0192 pair0192 192 192 156 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0192
    pair_query0192 holo_map156 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 61 61 0 0 2 61 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0195 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 61 2 61 156 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0195 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 61 2 156 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4089 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    61 2 2 0 0 61 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4148 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4089 (by decide +kernel) )) scalar030_06)

theorem coefficient_0192_0317 :
    rowColumnCheck integerGrams directData pair0192 317 = true :=
  row_decoded_column integerGrams directData pair0192 pair0317 317 pair_query0317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0317 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192
    pair0317 2 61 4 59 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0192.permutations pair_query0317.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0192 pair0317 192 317 156 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0317 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 59 61 140 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 4 61 16 1 2 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0193 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 59 2 16 1 14 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4091
    ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 4 2 140 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4146 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0192_0380 :
    rowColumnCheck integerGrams directData pair0192 380 = true :=
  row_decoded_column integerGrams directData pair0192 pair0380 380 pair_query0380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0380 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192 pair0380 2 61 5 60 0 0 0 0 0 pair_query0192.permutations pair_query0380.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0192 pair0380 192 380 156 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0380 holo_map156 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    60 61 132 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 5 61 24 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 5 60 2 24 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4092 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 5 2 132 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4147 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0192_0438 :
    rowColumnCheck integerGrams directData pair0192 438 = true :=
  row_decoded_column integerGrams directData pair0192 pair0438 438 pair_query0438.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0438 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192
    pair0438 2 61 6 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0192.permutations pair_query0438.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0192 pair0438 192 438 156 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0438 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 57 61 4 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0140
    ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 6 61 152 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0191 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 57 2 152 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4093
    ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 6 2 4 1 19 12 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4144 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0192_0499 :
    rowColumnCheck integerGrams directData pair0192 499 = true :=
  row_decoded_column integerGrams directData pair0192 pair0499 499 pair_query0499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192 pair0499 2 61 7 58 0 0 0 0 0 pair_query0192.permutations pair_query0499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0192 pair0499 192 499 156 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0499 holo_map156 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    58 61 12 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 58 7 61 144 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 58 2 144 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4094 ordered_query3888 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 7 2 12 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4145
    ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0192_0678 :
    rowColumnCheck integerGrams directData pair0192 678 = true :=
  row_decoded_column integerGrams directData pair0192 pair0678 678 pair_query0678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0678 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192 pair0678 2 61 10 63 0 0 0 0 0 pair_query0192.permutations pair_query0678.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0192 pair0678 192 678 156 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0678 holo_map156 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 63
    61 68 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 63 10 61 216 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query0731 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 10 63 2 216 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4097 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 10 2 68 1 29 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4150 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0192_0895 :
    rowColumnCheck integerGrams directData pair0192 895 = true :=
  row_decoded_column integerGrams directData pair0192 pair0895 895 pair_query0895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0895 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192 pair0895 2 61 14 62 0 0 0 0 0 pair_query0192.permutations pair_query0895.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0192 pair0895 192 895 156 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0895 holo_map156 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 62
    61 64 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 62 14 61 220 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query0999 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 14 62 2 220 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4101 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 14 2 64 1 39 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4149 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0192_1884 :
    rowColumnCheck integerGrams directData pair0192 1884 = true :=
  row_decoded_column integerGrams directData pair0192 pair1884 1884 pair_query1884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair1884 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192 pair1884 2 61 39 51 0 0 0 0 0 pair_query0192.permutations pair_query1884.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0192 pair1884 192 1884 156 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0192 pair_query1884 holo_map156 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 51 61 1 1 2 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 39 61 157 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 51 2 157 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4126 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 39 2 1 1 34 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4138 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0192_1935 :
    rowColumnCheck integerGrams directData pair0192 1935 = true :=
  row_decoded_column integerGrams directData pair0192 pair1935 1935 pair_query1935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair1935 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0192 pair1935 2 61 41 49 0 0 0 0 0 pair_query0192.permutations pair_query1935.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0192 pair1935 192 1935 156 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0192 pair_query1935 holo_map156 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 49 61 141 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 41 61 17 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 49 2 17 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4128 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 41 2 141 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4136 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0193_0193 :
    rowColumnCheck integerGrams directData pair0193 193 = true :=
  row_decoded_column integerGrams directData pair0193 pair0193 193 pair_query0193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0193 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0193 pair0193 2 62 2 62 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0193.permutations
    pair_query0193.permutations (row_hnum_of_cached_queries integerGrams directData pair0193 pair0193 193 193 220 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0193
    pair_query0193 holo_map220 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 62 62 0 0 2 62 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0196 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 62 2 62 220 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0196 ordered_query0196 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 2 62 2 220 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4156 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    62 2 2 0 0 62 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4216 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4156 (by decide +kernel) )) scalar030_06)

theorem coefficient_0193_0444 :
    rowColumnCheck integerGrams directData pair0193 444 = true :=
  row_decoded_column integerGrams directData pair0193 pair0444 444 pair_query0444.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0444 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193 pair0444 2 62 6 63 0 0 0 0 0 pair_query0193.permutations pair_query0444.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0193 pair0444 193 444 220 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0444 holo_map220 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    63 62 4 1 2 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 63 6 62 216 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query0464 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 63 2 216 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4160 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 6 2 4 1 29 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0193_0559 :
    rowColumnCheck integerGrams directData pair0193 559 = true :=
  row_decoded_column integerGrams directData pair0193 pair0559 559 pair_query0559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0559 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193
    pair0559 2 62 8 59 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0193.permutations pair_query0559.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0193 pair0559 193 559 220 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0559 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 59 62 204 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 8 62 16 1 2 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0193 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 59 2 16 1 15 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4162
    ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 8 2 204 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4213 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0193_0618 :
    rowColumnCheck integerGrams directData pair0193 618 = true :=
  row_decoded_column integerGrams directData pair0193 pair0618 618 pair_query0618.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0618 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193 pair0618 2 62 9 60 0 0 0 0 0 pair_query0193.permutations pair_query0618.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0193 pair0618 193 618 220 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0618 holo_map220 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9
    60 62 196 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 9 62 24 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 60 2 24 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4163 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 9 2 196 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4214 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0193_0672 :
    rowColumnCheck integerGrams directData pair0193 672 = true :=
  row_decoded_column integerGrams directData pair0193 pair0672 672 pair_query0672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0672 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193
    pair0672 2 62 10 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0193.permutations pair_query0672.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0193 pair0672 193 672 220 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0672 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 57 62 68 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0144 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 10 62 152 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0191 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 57 2 152 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4164
    ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 10 2 68 1 19 12 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4211 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0193_0729 :
    rowColumnCheck integerGrams directData pair0193 729 = true :=
  row_decoded_column integerGrams directData pair0193 pair0729 729 pair_query0729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193 pair0729 2 62 11 58 0 0 0 0 0 pair_query0193.permutations pair_query0729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0193 pair0729 193 729 220 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0729 holo_map220 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    58 62 76 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 58 11 62 144 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 58 2 144 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4165 ordered_query3888 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 11 2 76 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4212
    ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0193_0894 :
    rowColumnCheck integerGrams directData pair0193 894 = true :=
  row_decoded_column integerGrams directData pair0193 pair0894 894 pair_query0894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0894 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193 pair0894 2 62 14 61 0 0 0 0 0 pair_query0193.permutations pair_query0894.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0193 pair0894 193 894 220 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0894 holo_map220 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14
    61 62 64 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 14 62 156 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 61 2 156 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4168 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 14 2 64 1 29 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0193_1885 :
    rowColumnCheck integerGrams directData pair0193 1885 = true :=
  row_decoded_column integerGrams directData pair0193 pair1885 1885 pair_query1885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair1885 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193 pair1885 2 62 39 52 0 0 0 0 0 pair_query0193.permutations pair_query1885.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0193 pair1885 193 1885 220 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0193 pair_query1885 holo_map220 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 52 62 1 1 2 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 39 62 221 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 52 2 221 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4193 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 39 2 1 1 35 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4206 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0193_1960 :
    rowColumnCheck integerGrams directData pair0193 1960 = true :=
  row_decoded_column integerGrams directData pair0193 pair1960 1960 pair_query1960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair1960 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0193 pair1960 2 62 42 49 0 0 0 0 0 pair_query0193.permutations pair_query1960.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0193 pair1960 193 1960 220 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0193 pair_query1960 holo_map220 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    42 49 62 205 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 42 62 17 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 49 2 17 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4196 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 42 2 205 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4203 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0194_0194 :
    rowColumnCheck integerGrams directData pair0194 194 = true :=
  row_decoded_column integerGrams directData pair0194 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0194 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0194 pair0194 2 63 2 63 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0194.permutations
    pair_query0194.permutations (row_hnum_of_cached_queries integerGrams directData pair0194 pair0194 194 194 216 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0194
    pair_query0194 holo_map216 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 63 63 0 0 2 63 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0197 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 63 2 63 216 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0197 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 63 2 216 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4223 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    63 2 2 0 0 63 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4284 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4223 (by decide +kernel) )) scalar030_06)

theorem coefficient_0194_0443 :
    rowColumnCheck integerGrams directData pair0194 443 = true :=
  row_decoded_column integerGrams directData pair0194 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0443 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194 pair0443 2 63 6 62 0 0 0 0 0 pair_query0194.permutations pair_query0443.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0194 pair0443 194 443 216 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0443 holo_map216 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    62 63 4 1 2 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 62 6 63 220 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 62 2 220 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4227 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 6 2 4 1 39 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0194_0676 :
    rowColumnCheck integerGrams directData pair0194 676 = true :=
  row_decoded_column integerGrams directData pair0194 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0676 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194 pair0676 2 63 10 61 0 0 0 0 0 pair_query0194.permutations pair_query0676.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0194 pair0676 194 676 216 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0676 holo_map216 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    61 63 68 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 10 63 156 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 61 2 156 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4231 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 10 2 68 1 39 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0194_0785 :
    rowColumnCheck integerGrams directData pair0194 785 = true :=
  row_decoded_column integerGrams directData pair0194 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0785 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194
    pair0785 2 63 12 59 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0194.permutations pair_query0785.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0194 pair0785 194 785 216 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0785 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 59 63 200 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 12 63 16 1 2 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0193 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 59 2 16 1 16 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4233
    ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 12 2 200 2 16 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4280 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0194_0840 :
    rowColumnCheck integerGrams directData pair0194 840 = true :=
  row_decoded_column integerGrams directData pair0194 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0840 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194 pair0840 2 63 13 60 0 0 0 0 0 pair_query0194.permutations pair_query0840.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0194 pair0840 194 840 216 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0840 holo_map216 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13
    60 63 192 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 13 63 24 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 60 2 24 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4234 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 13 2 192 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4281 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0194_0890 :
    rowColumnCheck integerGrams directData pair0194 890 = true :=
  row_decoded_column integerGrams directData pair0194 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0890 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194
    pair0890 2 63 14 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0194.permutations pair_query0890.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0194 pair0890 194 890 216 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0890 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 57 63 64 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0148 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 14 63 152 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0191 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 57 2 152 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4235
    ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 14 2 64 1 19 12 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4278 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0194_0943 :
    rowColumnCheck integerGrams directData pair0194 943 = true :=
  row_decoded_column integerGrams directData pair0194 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0943 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194 pair0943 2 63 15 58 0 0 0 0 0 pair_query0194.permutations pair_query0943.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0194 pair0943 194 943 216 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0943 holo_map216 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15
    58 63 72 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 58 15 63 144 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 58 2 144 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4236 ordered_query3888 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 15 2 72 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4279
    ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0194_1886 :
    rowColumnCheck integerGrams directData pair0194 1886 = true :=
  row_decoded_column integerGrams directData pair0194 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair1886 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194 pair1886 2 63 39 53 0 0 0 0 0 pair_query0194.permutations pair_query1886.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0194 pair1886 194 1886 216 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0194 pair_query1886 holo_map216 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 53 63 1 1 2 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 39 63 217 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 53 2 217 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4260 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 39 2 1 1 36 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4274 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0194_1984 :
    rowColumnCheck integerGrams directData pair0194 1984 = true :=
  row_decoded_column integerGrams directData pair0194 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair1984 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0194 pair1984 2 63 43 49 0 0 0 0 0 pair_query0194.permutations pair_query1984.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0194 pair1984 194 1984 216 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0194 pair_query1984 holo_map216 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    43 49 63 201 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query3346 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 43 63 17 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 49 2 17 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4264 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 49 43 2 201 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4270 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0195_0195 :
    rowColumnCheck integerGrams directData pair0195 195 = true :=
  row_decoded_column integerGrams directData pair0195 pair0195 195 pair_query0195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair0195 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0195 pair0195 2 64 2 64 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0195.permutations
    pair_query0195.permutations (row_hnum_of_cached_queries integerGrams directData pair0195 pair0195 195 195 154 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0195
    pair_query0195 holo_map154 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 64 64 0 0 2 64 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0198 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 64 2 64 154 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0198 ordered_query0198 First066Data.first066_mixed_map154
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 2 64 2 154 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4290 ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 2 2 0 0 64 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4352 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4290 (by decide +kernel) )) scalar030_06)

theorem coefficient_0195_0995 :
    rowColumnCheck integerGrams directData pair0195 995 = true :=
  row_decoded_column integerGrams directData pair0195 pair0995 995 pair_query0995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair0995 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195
    pair0995 2 64 16 59 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0195.permutations pair_query0995.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0195 pair0995 195 995 154 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0195 pair_query0995 holo_map154
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 59 64 138 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 16 64 16 1 2 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0193 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 59 2 16 1 17 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4304
    ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 16 2 138 2 16 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4347 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
