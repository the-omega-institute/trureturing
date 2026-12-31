/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch008.coefficient_0235_2197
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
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

theorem coefficient_0235_2197 :
    rowColumnCheck integerGrams directData pair0235 2197 = true :=
  row_decoded_column integerGrams directData pair0235 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2197 3 40 54 64 0 0 0 0 0 pair_query0235.permutations pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2197 235 2197 1 1 3 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 54
    64 40 147 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query4328 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 54 40 146 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query3658 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 54 64 3 146 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2734 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 64 54 3 147 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2744 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2210 :
    rowColumnCheck integerGrams directData pair0235 2210 = true :=
  row_decoded_column integerGrams directData pair0235 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2210 3 40 55 65 0 0 0 0 0 pair_query0235.permutations pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2210 235 2210 1 1 3 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 55
    65 40 179 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query4395 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 55 40 178 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query3725 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 55 65 3 178 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2735 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 65 55 3 179 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2745 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2222 :
    rowColumnCheck integerGrams directData pair0235 2222 = true :=
  row_decoded_column integerGrams directData pair0235 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2222 3 40 56 66 0 0 0 0 0 pair_query0235.permutations pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2222 235 2222 1 1 3 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 56
    66 40 177 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query4462 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 56 40 176 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query3792 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 56 66 3 176 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2736 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 66 56 3 177 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2746 ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0236_0236 :
    rowColumnCheck integerGrams directData pair0236 236 = true :=
  row_decoded_column integerGrams directData pair0236 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0236 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0236 pair0236 3 41 3 41 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0236.permutations
    pair_query0236.permutations (row_hnum_of_cached_queries integerGrams directData pair0236 pair0236 236 236 133 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0236
    pair_query0236 holo_map133 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 41 41 0 0 3 41 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0242 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 41 3 41 133 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0242 ordered_query0242 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 3 41 3 133 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2750 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    41 3 3 0 0 41 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2788 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2750 (by decide +kernel) )) scalar030_06)

theorem coefficient_0236_0298 :
    rowColumnCheck integerGrams directData pair0236 298 = true :=
  row_decoded_column integerGrams directData pair0236 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0298 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236
    pair0298 3 41 4 40 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0236.permutations pair_query0298.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0236 pair0298 236 298 133 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0236 pair_query0298 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 40 41 132 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 4 41 1 1 3 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0241 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 40 3 1 1 14 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2751
    ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 4 3 132 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0236_0359 :
    rowColumnCheck integerGrams directData pair0236 359 = true :=
  row_decoded_column integerGrams directData pair0236 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0359 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236 pair0359 3 41 5 39 0 0 0 0 0 pair_query0236.permutations pair_query0359.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0236 pair0359 236 359 133 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0236 pair_query0359 holo_map133 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    39 41 140 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 5 41 9 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query0376 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 5 39 3 9 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2752 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 5 3 140 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0236_0419 :
    rowColumnCheck integerGrams directData pair0236 419 = true :=
  row_decoded_column integerGrams directData pair0236 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236 pair0419 3 41 6 38 0 0 0 0 0 pair_query0236.permutations pair_query0419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0236 pair0419 236 419 133 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0236 pair_query0419 holo_map133 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    38 41 12 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 38 6 41 137 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query0443 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 6 38 3 137 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2753 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 6 3 12 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0236_0478 :
    rowColumnCheck integerGrams directData pair0236 478 = true :=
  row_decoded_column integerGrams directData pair0236 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0478 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236
    pair0478 3 41 7 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0236.permutations pair_query0478.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0236 pair0478 236 478 133 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0236 pair_query0478 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 37 41 4 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0208
    ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 7 41 129 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0238 ordered_query0510 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 7 37 3 129 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2754 ordered_query2482 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 7 3 4 1 17 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2784 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0236_0714 :
    rowColumnCheck integerGrams directData pair0236 714 = true :=
  row_decoded_column integerGrams directData pair0236 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0714 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236 pair0714 3 41 11 43 0 0 0 0 0 pair_query0236.permutations pair_query0714.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0236 pair0714 236 714 133 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0236 pair_query0714 holo_map133 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 43
    41 68 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 43 11 41 193 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query0778 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 11 43 3 193 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2758 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 11 3 68 1 27 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0236_0927 :
    rowColumnCheck integerGrams directData pair0236 927 = true :=
  row_decoded_column integerGrams directData pair0236 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair0927 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236 pair0927 3 41 15 42 0 0 0 0 0 pair_query0236.permutations pair_query0927.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0236 pair0927 236 927 133 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0236 pair_query0927 holo_map133 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 42
    41 64 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 42 15 41 197 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query1046 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 15 42 3 197 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2762 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 15 3 64 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0236_2136 :
    rowColumnCheck integerGrams directData pair0236 2136 = true :=
  row_decoded_column integerGrams directData pair0236 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair2136 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236 pair2136 3 41 50 61 0 0 0 0 0 pair_query0236.permutations pair_query2136.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0236 pair2136 236 2136 133 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0236 pair_query2136 holo_map133 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    61 41 17 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 50 41 148 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 50 61 3 148 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2797 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 50 3 17 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2808 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0236_2151 :
    rowColumnCheck integerGrams directData pair0236 2151 = true :=
  row_decoded_column integerGrams directData pair0236 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0236 pair2151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0236 pair2151 3 41 51 60 0 0 0 0 0 pair_query0236.permutations pair_query2151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0236 pair2151 236 2151 133 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0236 pair_query2151 holo_map133 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 51
    60 41 149 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 51 41 16 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 60 3 16 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 60 51 3 149 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2807 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0237_0237 :
    rowColumnCheck integerGrams directData pair0237 237 = true :=
  row_decoded_column integerGrams directData pair0237 pair0237 237 pair_query0237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0237 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0237 pair0237 3 42 3 42 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0237.permutations
    pair_query0237.permutations (row_hnum_of_cached_queries integerGrams directData pair0237 pair0237 237 237 197 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0237
    pair_query0237 holo_map197 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 42 42 0 0 3 42 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0243 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 42 3 42 197 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0243 ordered_query0243 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 3 42 3 197 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2817 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    42 3 3 0 0 42 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2856 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2817 (by decide +kernel) )) scalar030_06)

theorem coefficient_0237_0484 :
    rowColumnCheck integerGrams directData pair0237 484 = true :=
  row_decoded_column integerGrams directData pair0237 pair0484 484 pair_query0484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0484 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237 pair0484 3 42 7 43 0 0 0 0 0 pair_query0237.permutations pair_query0484.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0237 pair0484 237 484 197 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0237 pair_query0484 holo_map197 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    43 42 4 1 3 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 43 7 42 193 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query0511 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 7 43 3 193 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2821 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 7 3 4 1 27 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0237_0540 :
    rowColumnCheck integerGrams directData pair0237 540 = true :=
  row_decoded_column integerGrams directData pair0237 pair0540 540 pair_query0540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0540 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237
    pair0540 3 42 8 40 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0237.permutations pair_query0540.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0237 pair0540 237 540 197 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0237 pair_query0540 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 40 42 196 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 8 42 1 1 3 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0241 ordered_query0578 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 40 3 1 1 15 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2822
    ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 8 3 196 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0237_0597 :
    rowColumnCheck integerGrams directData pair0237 597 = true :=
  row_decoded_column integerGrams directData pair0237 pair0597 597 pair_query0597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0597 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237 pair0597 3 42 9 39 0 0 0 0 0 pair_query0237.permutations pair_query0597.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0237 pair0597 237 597 197 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0237 pair_query0597 holo_map197 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9
    39 42 204 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 9 42 9 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query0645 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 9 39 3 9 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2823 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 9 3 204 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0237_0653 :
    rowColumnCheck integerGrams directData pair0237 653 = true :=
  row_decoded_column integerGrams directData pair0237 pair0653 653 pair_query0653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0653 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237 pair0653 3 42 10 38 0 0 0 0 0 pair_query0237.permutations pair_query0653.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0237 pair0653 237 653 197 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0237 pair_query0653 holo_map197 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    38 42 76 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 38 10 42 137 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query0712 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 10 38 3 137 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2824 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 10 3 76 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0237_0708 :
    rowColumnCheck integerGrams directData pair0237 708 = true :=
  row_decoded_column integerGrams directData pair0237 pair0708 708 pair_query0708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0708 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237
    pair0708 3 42 11 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0237.permutations pair_query0708.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0237 pair0708 237 708 197 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0237 pair_query0708 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 37 42 68 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0212 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 11 42 129 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0238 ordered_query0779 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 11 37 3 129 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2825 ordered_query2482 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 11 3 68 1 17 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2851 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0237_0926 :
    rowColumnCheck integerGrams directData pair0237 926 = true :=
  row_decoded_column integerGrams directData pair0237 pair0926 926 pair_query0926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair0926 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237 pair0926 3 42 15 41 0 0 0 0 0 pair_query0237.permutations pair_query0926.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0237 pair0926 237 926 197 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0237 pair_query0926 holo_map197 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15
    41 42 64 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 41 15 42 133 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query1047 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 15 41 3 133 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2829 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 15 3 64 1 27 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0237_2137 :
    rowColumnCheck integerGrams directData pair0237 2137 = true :=
  row_decoded_column integerGrams directData pair0237 pair2137 2137 pair_query2137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair2137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237 pair2137 3 42 50 62 0 0 0 0 0 pair_query0237.permutations pair_query2137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0237 pair2137 237 2137 197 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0237 pair_query2137 holo_map197 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    62 42 17 1 3 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 50 42 212 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query3392 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 50 62 3 212 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2864 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 62 50 3 17 1 25 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2876 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0237_2166 :
    rowColumnCheck integerGrams directData pair0237 2166 = true :=
  row_decoded_column integerGrams directData pair0237 pair2166 2166 pair_query2166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0237 pair2166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0237 pair2166 3 42 52 60 0 0 0 0 0 pair_query0237.permutations pair_query2166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0237 pair2166 237 2166 197 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0237 pair_query2166 holo_map197 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 52
    60 42 213 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query4062 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 52 42 16 1 3 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 52 60 3 16 1 35 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2866 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 60 52 3 213 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2874 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0238_0238 :
    rowColumnCheck integerGrams directData pair0238 238 = true :=
  row_decoded_column integerGrams directData pair0238 pair0238 238 pair_query0238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0238 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0238 pair0238 3 43 3 43 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0238.permutations
    pair_query0238.permutations (row_hnum_of_cached_queries integerGrams directData pair0238 pair0238 238 238 193 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0238
    pair_query0238 holo_map193 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 43 43 0 0 3 43 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 43 3 43 193 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0244 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 3 43 3 193 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2884 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    43 3 3 0 0 43 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2924 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2884 (by decide +kernel) )) scalar030_06)

theorem coefficient_0238_0483 :
    rowColumnCheck integerGrams directData pair0238 483 = true :=
  row_decoded_column integerGrams directData pair0238 pair0483 483 pair_query0483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0483 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238 pair0483 3 43 7 42 0 0 0 0 0 pair_query0238.permutations pair_query0483.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0238 pair0483 238 483 193 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0483 holo_map193 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    42 43 4 1 3 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 42 7 43 197 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 42 3 197 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2888 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 7 3 4 1 37 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0238_0712 :
    rowColumnCheck integerGrams directData pair0238 712 = true :=
  row_decoded_column integerGrams directData pair0238 pair0712 712 pair_query0712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0712 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238 pair0712 3 43 11 41 0 0 0 0 0 pair_query0238.permutations pair_query0712.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0238 pair0712 238 712 193 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0712 holo_map193 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    41 43 68 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 41 11 43 133 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 41 3 133 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2892 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 11 3 68 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0238_0766 :
    rowColumnCheck integerGrams directData pair0238 766 = true :=
  row_decoded_column integerGrams directData pair0238 pair0766 766 pair_query0766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0766 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238
    pair0766 3 43 12 40 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0238.permutations pair_query0766.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0238 pair0766 238 766 193 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0766 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 40 43 192 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 12 43 1 1 3 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0241 ordered_query0847 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 40 3 1 1 16 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2893
    ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 12 3 192 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0238_0819 :
    rowColumnCheck integerGrams directData pair0238 819 = true :=
  row_decoded_column integerGrams directData pair0238 pair0819 819 pair_query0819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238 pair0819 3 43 13 39 0 0 0 0 0 pair_query0238.permutations pair_query0819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0238 pair0819 238 819 193 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0819 holo_map193 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13
    39 43 200 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 13 43 9 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 39 3 9 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2894 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 13 3 200 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0874
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0238_0871 :
    rowColumnCheck integerGrams directData pair0238 871 = true :=
  row_decoded_column integerGrams directData pair0238 pair0871 871 pair_query0871.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0871 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238 pair0871 3 43 14 38 0 0 0 0 0 pair_query0238.permutations pair_query0871.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0238 pair0871 238 871 193 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0871 holo_map193 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14
    38 43 72 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 38 14 43 137 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 38 3 137 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2895 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 14 3 72 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0238_0922 :
    rowColumnCheck integerGrams directData pair0238 922 = true :=
  row_decoded_column integerGrams directData pair0238 pair0922 922 pair_query0922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0922 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238
    pair0922 3 43 15 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0238.permutations pair_query0922.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0238 pair0922 238 922 193 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0922 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 37 43 64 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0216 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 15 43 129 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0238 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 15 37 3 129 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2896 ordered_query2482 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 15 3 64 1 17 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2918 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0238_2138 :
    rowColumnCheck integerGrams directData pair0238 2138 = true :=
  row_decoded_column integerGrams directData pair0238 pair2138 2138 pair_query2138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair2138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238 pair2138 3 43 50 63 0 0 0 0 0 pair_query0238.permutations pair_query2138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0238 pair2138 238 2138 193 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0238 pair_query2138 holo_map193 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    63 43 17 1 3 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 50 43 208 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query3393 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 50 63 3 208 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2931 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 50 3 17 1 26 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0238_2180 :
    rowColumnCheck integerGrams directData pair0238 2180 = true :=
  row_decoded_column integerGrams directData pair0238 pair2180 2180 pair_query2180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair2180 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0238 pair2180 3 43 53 60 0 0 0 0 0 pair_query0238.permutations pair_query2180.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0238 pair2180 238 2180 193 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0238 pair_query2180 holo_map193 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 53
    60 43 209 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 53 43 16 1 3 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 60 3 16 1 36 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2934 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 60 53 3 209 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2941 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0239_0239 :
    rowColumnCheck integerGrams directData pair0239 239 = true :=
  row_decoded_column integerGrams directData pair0239 pair0239 239 pair_query0239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair0239 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0239 pair0239 3 44 3 44 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0239.permutations
    pair_query0239.permutations (row_hnum_of_cached_queries integerGrams directData pair0239 pair0239 239 239 131 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0239
    pair_query0239 holo_map131 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 44 44 0 0 3 44 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0245 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 44 3 44 131 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0245 ordered_query0245 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 3 44 3 131 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2951 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    44 3 3 0 0 44 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2992 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2951 (by decide +kernel) )) scalar030_06)

theorem coefficient_0239_0976 :
    rowColumnCheck integerGrams directData pair0239 976 = true :=
  row_decoded_column integerGrams directData pair0239 pair0976 976 pair_query0976.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair0976 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239
    pair0976 3 44 16 40 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0239.permutations pair_query0976.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0239 pair0976 239 976 131 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0239 pair_query0976 holo_map131
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 40 44 130 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query2724 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 16 44 1 1 3 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0241 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 16 40 3 1 1 17 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2964
    ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 40 16 3 130 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2988 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0239_1025 :
    rowColumnCheck integerGrams directData pair0239 1025 = true :=
  row_decoded_column integerGrams directData pair0239 pair1025 1025 pair_query1025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1025 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239 pair1025 3 44 17 39 0 0 0 0 0 pair_query0239.permutations pair_query1025.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0239 pair1025 239 1025 131 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1025 holo_map131 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 39 44 138 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query2657 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 17 44 9 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 39 3 9 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2965 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 39 17 3 138 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2987 ordered_query1142
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0239_1073 :
    rowColumnCheck integerGrams directData pair0239 1073 = true :=
  row_decoded_column integerGrams directData pair0239 pair1073 1073 pair_query1073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239 pair1073 3 44 18 38 0 0 0 0 0 pair_query0239.permutations pair_query1073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0239 pair1073 239 1073 131 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1073 holo_map131 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 38 44 10 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query2590 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 38 18 44 137 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query1250 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 18 38 3 137 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2966 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 38 18 3 10 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2986 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0239_1120 :
    rowColumnCheck integerGrams directData pair0239 1120 = true :=
  row_decoded_column integerGrams directData pair0239 pair1120 1120 pair_query1120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1120 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239
    pair1120 3 44 19 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0239.permutations pair_query1120.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0239 pair1120 239 1120 131 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1120 holo_map131
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 37 44 2 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0220 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37
    19 44 129 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0238 ordered_query1317 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 19 37 3 129 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2967
    ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 19 3 2 1 17 13 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2985 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0239_1437 :
    rowColumnCheck integerGrams directData pair0239 1437 = true :=
  row_decoded_column integerGrams directData pair0239 pair1437 1437 pair_query1437.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1437 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239 pair1437 3 44 26 46 0 0 0 0 0 pair_query0239.permutations pair_query1437.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0239 pair1437 239 1437 131 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1437 holo_map131 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    46 44 34 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 26 44 161 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query1786 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 26 46 3 161 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2974 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 26 3 34 1 27 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0239_1695 :
    rowColumnCheck integerGrams directData pair0239 1695 = true :=
  row_decoded_column integerGrams directData pair0239 pair1695 1695 pair_query1695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1695 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239 pair1695 3 44 33 45 0 0 0 0 0 pair_query0239.permutations pair_query1695.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0239 pair1695 239 1695 131 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1695 holo_map131 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33
    45 44 32 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 33 44 163 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query2255 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 33 45 3 163 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2981 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 33 3 32 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0239_2139 :
    rowColumnCheck integerGrams directData pair0239 2139 = true :=
  row_decoded_column integerGrams directData pair0239 pair2139 2139 pair_query2139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair2139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239 pair2139 3 44 50 64 0 0 0 0 0 pair_query0239.permutations pair_query2139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0239 pair2139 239 2139 131 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0239 pair_query2139 holo_map131 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    64 44 17 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 50 44 146 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query3394 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 50 64 3 146 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2998 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64 50 3 17 1 27 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3012 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0239_2193 :
    rowColumnCheck integerGrams directData pair0239 2193 = true :=
  row_decoded_column integerGrams directData pair0239 pair2193 2193 pair_query2193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair2193 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0239 pair2193 3 44 54 60 0 0 0 0 0 pair_query0239.permutations pair_query2193.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0239 pair2193 239 2193 131 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0239 pair_query2193 holo_map131 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 54
    60 44 147 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query4064 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 54 44 16 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 60 3 16 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 60 54 3 147 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3008 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0240_0240 :
    rowColumnCheck integerGrams directData pair0240 240 = true :=
  row_decoded_column integerGrams directData pair0240 pair0240 240 pair_query0240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair0240 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0240 pair0240 3 45 3 45 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0240.permutations
    pair_query0240.permutations (row_hnum_of_cached_queries integerGrams directData pair0240 pair0240 240 240 163 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0240
    pair_query0240 holo_map163 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 45 45 0 0 3 45 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0246 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 45 3 45 163 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0246 ordered_query0246 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 3 45 3 163 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3018 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    45 3 3 0 0 45 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3060 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3018 (by decide +kernel) )) scalar030_06)

theorem coefficient_0240_1129 :
    rowColumnCheck integerGrams directData pair0240 1129 = true :=
  row_decoded_column integerGrams directData pair0240 pair1129 1129 pair_query1129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair1129 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240 pair1129 3 45 19 46 0 0 0 0 0 pair_query0240.permutations pair_query1129.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0240 pair1129 240 1129 163 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0240 pair_query1129 holo_map163 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 46 45 2 1 3 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 19 45 161 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query1318 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 19 46 3 161 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3034 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 19 3 2 1 27 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3061 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0240_1305 :
    rowColumnCheck integerGrams directData pair0240 1305 = true :=
  row_decoded_column integerGrams directData pair0240 pair1305 1305 pair_query1305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair1305 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240
    pair1305 3 45 23 40 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0240.permutations pair_query1305.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0240 pair1305 240 1305 163 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0240 pair_query1305 holo_map163
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 40 45 162 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query2725 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 23 45 1 1 3 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0241 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 23 40 3 1 1 18 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3038
    ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 40 23 3 162 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3055 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0240_1347 :
    rowColumnCheck integerGrams directData pair0240 1347 = true :=
  row_decoded_column integerGrams directData pair0240 pair1347 1347 pair_query1347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair1347 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240 pair1347 3 45 24 39 0 0 0 0 0 pair_query0240.permutations pair_query1347.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0240 pair1347 240 1347 163 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0240 pair_query1347 holo_map163 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    24 39 45 170 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query2658 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 24 45 9 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 39 3 9 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3039 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 39 24 3 170 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3054 ordered_query1611
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0240_1388 :
    rowColumnCheck integerGrams directData pair0240 1388 = true :=
  row_decoded_column integerGrams directData pair0240 pair1388 1388 pair_query1388.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair1388 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240 pair1388 3 45 25 38 0 0 0 0 0 pair_query0240.permutations pair_query1388.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0240 pair1388 240 1388 163 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0240 pair_query1388 holo_map163 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 38 45 42 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query2591 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 38 25 45 137 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query1720 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 25 38 3 137 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3040 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 38 25 3 42 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3053 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0240_1428 :
    rowColumnCheck integerGrams directData pair0240 1428 = true :=
  row_decoded_column integerGrams directData pair0240 pair1428 1428 pair_query1428.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair1428 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240
    pair1428 3 45 26 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0240.permutations pair_query1428.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0240 pair1428 240 1428 163 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0240 pair_query1428 holo_map163
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 37 45 34 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0227 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37
    26 45 129 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0238 ordered_query1787 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 26 37 3 129 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3041
    ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 26 3 34 1 17 13 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3052 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0240_1694 :
    rowColumnCheck integerGrams directData pair0240 1694 = true :=
  row_decoded_column integerGrams directData pair0240 pair1694 1694 pair_query1694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair1694 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240 pair1694 3 45 33 44 0 0 0 0 0 pair_query0240.permutations pair_query1694.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0240 pair1694 240 1694 163 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0240 pair_query1694 holo_map163 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    33 44 45 32 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 44 33 45 131 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query2256 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 33 44 3 131 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3048 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 33 3 32 1 27 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0240_2140 :
    rowColumnCheck integerGrams directData pair0240 2140 = true :=
  row_decoded_column integerGrams directData pair0240 pair2140 2140 pair_query2140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair2140 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240 pair2140 3 45 50 65 0 0 0 0 0 pair_query0240.permutations pair_query2140.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0240 pair2140 240 2140 163 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0240 pair_query2140 holo_map163 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    65 45 17 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 50 45 178 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query3395 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 50 65 3 178 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3065 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 65 50 3 17 1 28 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3080 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0240_2205 :
    rowColumnCheck integerGrams directData pair0240 2205 = true :=
  row_decoded_column integerGrams directData pair0240 pair2205 2205 pair_query2205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair2205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0240 pair2205 3 45 55 60 0 0 0 0 0 pair_query0240.permutations pair_query2205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0240 pair2205 240 2205 163 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0240 pair_query2205 holo_map163 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 55
    60 45 179 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query4065 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 55 45 16 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 60 3 16 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3070 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 60 55 3 179 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3075 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0241_0241 :
    rowColumnCheck integerGrams directData pair0241 241 = true :=
  row_decoded_column integerGrams directData pair0241 pair0241 241 pair_query0241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair0241 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0241 pair0241 3 46 3 46 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0241.permutations
    pair_query0241.permutations (row_hnum_of_cached_queries integerGrams directData pair0241 pair0241 241 241 161 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0241
    pair_query0241 holo_map161 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 46 46 0 0 3 46 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0247 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 46 3 46 161 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0247 ordered_query0247 First066Data.first066_mixed_map161
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 3 46 3 161 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3085 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 46 3 3 0 0 46 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3128 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3085 (by decide +kernel) )) scalar030_06)

theorem coefficient_0241_1128 :
    rowColumnCheck integerGrams directData pair0241 1128 = true :=
  row_decoded_column integerGrams directData pair0241 pair1128 1128 pair_query1128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair1128 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241 pair1128 3 46 19 45 0 0 0 0 0 pair_query0241.permutations pair_query1128.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0241 pair1128 241 1128 161 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0241 pair_query1128 holo_map161 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 45 46 2 1 3 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 19 46 163 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query1319 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 19 45 3 163 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3101 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 19 3 2 1 37 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3127 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0241_1435 :
    rowColumnCheck integerGrams directData pair0241 1435 = true :=
  row_decoded_column integerGrams directData pair0241 pair1435 1435 pair_query1435.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair1435 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241 pair1435 3 46 26 44 0 0 0 0 0 pair_query0241.permutations pair_query1435.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0241 pair1435 241 1435 161 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0241 pair_query1435 holo_map161 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    26 44 46 34 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 44 26 46 131 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query1788 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 26 44 3 131 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3108 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 26 3 34 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0241_1585 :
    rowColumnCheck integerGrams directData pair0241 1585 = true :=
  row_decoded_column integerGrams directData pair0241 pair1585 1585 pair_query1585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair1585 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241
    pair1585 3 46 30 40 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0241.permutations pair_query1585.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0241 pair1585 241 1585 161 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0241 pair_query1585 holo_map161
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 40 46 160 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40
    30 46 1 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0241 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 30 40 3 1 1 19 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3112 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 40 30 3 160 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3122 ordered_query2013 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) )) scalar030_04)

theorem coefficient_0241_1620 :
    rowColumnCheck integerGrams directData pair0241 1620 = true :=
  row_decoded_column integerGrams directData pair0241 pair1620 1620 pair_query1620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair1620 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241 pair1620 3 46 31 39 0 0 0 0 0 pair_query0241.permutations pair_query1620.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0241 pair1620 241 1620 161 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0241 pair_query1620 holo_map161 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    31 39 46 168 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 31 46 9 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 39 3 9 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3113 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 39 31 3 168 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3121 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0241_1654 :
    rowColumnCheck integerGrams directData pair0241 1654 = true :=
  row_decoded_column integerGrams directData pair0241 pair1654 1654 pair_query1654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair1654 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241 pair1654 3 46 32 38 0 0 0 0 0 pair_query0241.permutations pair_query1654.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0241 pair1654 241 1654 161 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0241 pair_query1654 holo_map161 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 38 46 40 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 38 32 46 137 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 38 3 137 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3114 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 38 32 3 40 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3120 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0241_1687 :
    rowColumnCheck integerGrams directData pair0241 1687 = true :=
  row_decoded_column integerGrams directData pair0241 pair1687 1687 pair_query1687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair1687 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241
    pair1687 3 46 33 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0241.permutations pair_query1687.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0241 pair1687 241 1687 161 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0241 pair_query1687 holo_map161
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 37 46 32 1 3 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0234 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37
    33 46 129 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0238 ordered_query2257 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 33 37 3 129 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3115
    ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 33 3 32 1 17 13 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3119 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0693 (by decide +kernel) )) scalar030_03)

theorem coefficient_0241_2141 :
    rowColumnCheck integerGrams directData pair0241 2141 = true :=
  row_decoded_column integerGrams directData pair0241 pair2141 2141 pair_query2141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair2141 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241 pair2141 3 46 50 66 0 0 0 0 0 pair_query0241.permutations pair_query2141.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0241 pair2141 241 2141 161 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0241 pair_query2141 holo_map161 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    66 46 17 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 50 46 176 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query3396 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 50 66 3 176 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3132 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 50 3 17 1 29 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3148 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0241_2216 :
    rowColumnCheck integerGrams directData pair0241 2216 = true :=
  row_decoded_column integerGrams directData pair0241 pair2216 2216 pair_query2216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0241 pair2216 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0241 pair2216 3 46 56 60 0 0 0 0 0 pair_query0241.permutations pair_query2216.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0241 pair2216 241 2216 161 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0241 pair_query2216 holo_map161 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 56
    60 46 177 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query4066 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 56 46 16 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 60 3 16 1 39 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 60 56 3 177 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3142 ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0242_0050 :
    rowColumnCheck integerGrams directData pair0242 50 = true :=
  row_decoded_column integerGrams directData pair0242 pair0050 50 pair_query0050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0050 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0242 pair0050 3 47 0 50 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0242.permutations
    pair_query0050.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair0050 242 50 145 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query0050 holo_map145 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 50 47 128 1 10 18 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    50 0 47 17 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0251 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 50 3 17 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 50 0 3 128 1 8 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3199 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0320 (by decide +kernel) )) scalar030_05)

theorem coefficient_0242_0115 :
    rowColumnCheck integerGrams directData pair0242 115 = true :=
  row_decoded_column integerGrams directData pair0242 pair0115 115 pair_query0115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0242 pair0115 3 47 1 49 0 0 0 0 0 pair_query0242.permutations pair_query0115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0242 pair0115 242 115 145 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0242 pair_query0115 holo_map145 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    49 47 136 1 30 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1218 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 1 47 25 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 49 3 25 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3150 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 1 3 136 1 8 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0340 (by decide +kernel) )) scalar065_10)

theorem coefficient_0242_0179 :
    rowColumnCheck integerGrams directData pair0242 179 = true :=
  row_decoded_column integerGrams directData pair0242 pair0179 179 pair_query0179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0242 pair0179 3 47 2 48 0 0 0 0 0 pair_query0242.permutations pair_query0179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0242 pair0179 242 179 145 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0242 pair_query0179 holo_map145 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    48 47 8 1 30 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 48 2 47 153 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 48 3 153 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3151 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 2 3 8 1 8 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0340 (by decide +kernel) )) scalar065_10)

theorem coefficient_0242_0242 :
    rowColumnCheck integerGrams directData pair0242 242 = true :=
  row_decoded_column integerGrams directData pair0242 pair0242 242 pair_query0242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0242 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0242
    pair0242 3 47 3 47 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0242.permutations pair_query0242.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0242 pair0242 242 242 145 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0242 pair_query0242 holo_map145 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 47 47 0 0 3 47 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 3 47 145 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0248 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 47 3 145 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3152 ordered_query3152
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 3 3 0 0 47 3 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3196 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3152 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0242_0492 :
    rowColumnCheck integerGrams directData pair0242 492 = true :=
  row_decoded_column integerGrams directData pair0242 pair0492 492 pair_query0492.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0492 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0242 pair0492 3 47 7 51 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0242.permutations
    pair_query0492.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair0492 242 492 145 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query0492 holo_map145 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 51 47 4 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0208 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    51 7 47 149 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0252 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 51 3 149 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3156
    ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 7 3 4 1 8 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0242_0723 :
    rowColumnCheck integerGrams directData pair0242 723 = true :=
  row_decoded_column integerGrams directData pair0242 pair0723 723 pair_query0723.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0723 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0242 pair0723 3 47 11 52 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0242.permutations
    pair_query0723.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair0723 242 723 145 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query0723 holo_map145 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 52 47 68 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0212 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    52 11 47 213 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0253 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 52 3 213 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3160
    ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 11 3 68 1 8 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0242_0938 :
    rowColumnCheck integerGrams directData pair0242 938 = true :=
  row_decoded_column integerGrams directData pair0242 pair0938 938 pair_query0938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair0938 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0242 pair0938 3 47 15 53 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0242.permutations
    pair_query0938.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair0938 242 938 145 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query0938 holo_map145 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 53 47 64 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0216 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    53 15 47 209 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0254 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 53 3 209 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3164
    ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 15 3 64 1 8 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3202 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0242_1137 :
    rowColumnCheck integerGrams directData pair0242 1137 = true :=
  row_decoded_column integerGrams directData pair0242 pair1137 1137 pair_query1137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1137 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0242 pair1137 3 47 19 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0242.permutations
    pair_query1137.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair1137 242 1137 145 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query1137 holo_map145 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 54 47 2 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0220 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 54 19 47 147 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0255 ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 19 54 3 147 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3168 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    54 19 3 2 1 8 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3203 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0333 (by decide +kernel) )) scalar063_03)

theorem coefficient_0242_1446 :
    rowColumnCheck integerGrams directData pair0242 1446 = true :=
  row_decoded_column integerGrams directData pair0242 pair1446 1446 pair_query1446.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1446 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0242 pair1446 3 47 26 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0242.permutations
    pair_query1446.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair1446 242 1446 145 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query1446 holo_map145 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 55 47 34 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0227 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 55 26 47 179 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0256 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 26 55 3 179 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3175 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    55 26 3 34 1 8 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3204 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0333 (by decide +kernel) )) scalar063_03)

theorem coefficient_0242_1706 :
    rowColumnCheck integerGrams directData pair0242 1706 = true :=
  row_decoded_column integerGrams directData pair0242 pair1706 1706 pair_query1706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1706 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0242 pair1706 3 47 33 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0242.permutations
    pair_query1706.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair1706 242 1706 145 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query1706 holo_map145 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 56 47 32 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0234 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 56 33 47 177 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0257 ordered_query2258 First066Data.first066_mixed_map177
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 33 56 3 177 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3182 ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 33 3 32 1 8 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3205 ordered_query2214 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333 (by decide +kernel) )) scalar063_03)

theorem coefficient_0242_1836 :
    rowColumnCheck integerGrams directData pair0242 1836 = true :=
  row_decoded_column integerGrams directData pair0242 pair1836 1836 pair_query1836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1836 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0242 pair1836 3 47 37 60 0 0 0 0 0 pair_query0242.permutations pair_query1836.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0242 pair1836 242 1836 145 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0242 pair_query1836 holo_map145 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    37 60 47 129 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 37 47 16 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 60 3 16 1 20 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 37 3 129 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3209 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0242_1864 :
    rowColumnCheck integerGrams directData pair0242 1864 = true :=
  row_decoded_column integerGrams directData pair0242 pair1864 1864 pair_query1864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1864 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0242
    pair1864 3 47 38 59 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0242.permutations pair_query1864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0242 pair1864 242 1864 145 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0242 pair_query1864 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38 59 47 137 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0239 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 59 38 47 24 2 9 25 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0260 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 38 59 3 24 2 20 18 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3187
    ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 38 3 137 2 20 18
    28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3208 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0242_1891 :
    rowColumnCheck integerGrams directData pair0242 1891 = true :=
  row_decoded_column integerGrams directData pair0242 pair1891 1891 pair_query1891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1891 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0242 pair1891 3 47 39 58 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0242.permutations
    pair_query1891.permutations (row_hnum_of_cached_queries integerGrams directData pair0242 pair1891 242 1891 145 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0242
    pair_query1891 holo_map145 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 39 58 47 9 2 9 25 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0240 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    58 39 47 152 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0259 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 58 3 152 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3188 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 58 39 3 9 2 20 18 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3207 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0242_1917 :
    rowColumnCheck integerGrams directData pair0242 1917 = true :=
  row_decoded_column integerGrams directData pair0242 pair1917 1917 pair_query1917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0242 pair1917 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0242 pair1917 3 47 40 57 0 0 0 0 0 pair_query0242.permutations pair_query1917.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0242 pair1917 242 1917 145 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0242 pair_query1917 holo_map145 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 57 47 1 1 3 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 57 40 47 144 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 57 3 144 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query3822
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 40 3 1 1 20 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
