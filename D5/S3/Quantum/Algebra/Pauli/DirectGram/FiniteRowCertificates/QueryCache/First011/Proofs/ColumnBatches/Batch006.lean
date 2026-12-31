/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch006.coefficient_0718_0607
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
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

theorem coefficient_0718_0607 :
    rowColumnCheck integerGrams directData pair0718 607 = true :=
  row_decoded_column integerGrams directData pair0718 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0718 pair0607 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0718 pair0607 11 47 9 49 0 0 0 0 0 pair_query0718.permutations pair_query0607.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0718 pair0607 718 607 213 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0718 pair_query0607 holo_map213 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9
    49 47 136 1 32 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 49 9 47 93 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0786 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9 49 11 93 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 9 11 136 1 8 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0342 (by decide +kernel) )) scalar065_10)

theorem coefficient_0718_0663 :
    rowColumnCheck integerGrams directData pair0718 663 = true :=
  row_decoded_column integerGrams directData pair0718 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0718 pair0663 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0718 pair0663 11 47 10 48 0 0 0 0 0 pair_query0718.permutations pair_query0663.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0718 pair0663 718 663 213 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0718 pair_query0663 holo_map213 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 48 47 8 1 32 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 48 10 47 221 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0785 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 48 11 221 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 10 11 8 1 8 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0342 (by decide +kernel) )) scalar065_10)

theorem coefficient_0718_0718 :
    rowColumnCheck integerGrams directData pair0718 718 = true :=
  row_decoded_column integerGrams directData pair0718 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0718 pair0718 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0718 pair0718 11 47 11 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0718.permutations
    pair_query0718.permutations (row_hnum_of_cached_queries integerGrams directData pair0718 pair0718 718 718 213 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0718
    pair_query0718 holo_map213 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 47 47 0 0 11 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0748 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0784 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 47 11 47 213 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0784 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 47 11 213 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3160 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 11 11 0 0 47 11 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3160 (by decide +kernel) )) scalar036_03)

theorem coefficient_0718_0936 :
    rowColumnCheck integerGrams directData pair0718 936 = true :=
  row_decoded_column integerGrams directData pair0718 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0718 pair0936 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0718 pair0936 11 47 15 51 0 0 0 0 0 pair_query0718.permutations pair_query0936.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0718 pair0936 718 936 213 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0718 pair_query0936 holo_map213 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 51 47 4 1 23 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0938 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 51 15 47 209 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0788 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 51 11 209 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 15 11 4 1 8 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0353 (by decide +kernel) )) scalar065_10)

theorem coefficient_0718_1922 :
    rowColumnCheck integerGrams directData pair0718 1922 = true :=
  row_decoded_column integerGrams directData pair0718 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0718 pair1922 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0718 pair1922 11 47 40 62 0 0 0 0 0 pair_query0718.permutations pair_query1922.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0718 pair1922 718 1922 213 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0718 pair_query1922 holo_map213 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    40 62 47 69 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0777 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 62 40 47 144 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0799 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 62 11 144 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query4165
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 40 11 69 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3211 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0718_1971 :
    rowColumnCheck integerGrams directData pair0718 1971 = true :=
  row_decoded_column integerGrams directData pair0718 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0718 pair1971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0718 pair1971 11 47 42 60 0 0 0 0 0 pair_query0718.permutations pair_query1971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0718 pair1971 718 1971 213 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0718 pair_query1971 holo_map213 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    42 60 47 129 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0779 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 60 42 47 84 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0797 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 60 11 84 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query4031
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 42 11 129 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3209 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0719_0183 :
    rowColumnCheck integerGrams directData pair0719 183 = true :=
  row_decoded_column integerGrams directData pair0719 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719 pair0183 11 48 2 52 0 0 0 0 0 pair_query0719.permutations pair_query0183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0719 pair0183 719 183 221 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0719 pair_query0183 holo_map221 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2
    52 48 76 2 19 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 52 2 48 145 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0789 ordered_query0182 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 52 11 145 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 2 11 76 2 6 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0719_0434 :
    rowColumnCheck integerGrams directData pair0719 434 = true :=
  row_decoded_column integerGrams directData pair0719 pair0434 434 pair_query0434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0434 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0719 pair0434 11 48 6 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0719.permutations
    pair_query0434.permutations (row_hnum_of_cached_queries integerGrams directData pair0719 pair0434 719 434 221 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0719
    pair_query0434 holo_map221 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 53 48 72 2 23 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    53 6 48 149 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0790 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 53 11 149 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3222
    ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 6 11 72 2 6 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3269 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0719_0549 :
    rowColumnCheck integerGrams directData pair0719 549 = true :=
  row_decoded_column integerGrams directData pair0719 pair0549 549 pair_query0549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0549 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719 pair0549 11 48 8 49 0 0 0 0 0 pair_query0719.permutations pair_query0549.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0719 pair0549 719 549 221 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0719 pair_query0549 holo_map221 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8
    49 48 128 1 12 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 49 8 48 93 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0786 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 8 49 11 93 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3224 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 8 11 128 1 38 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1522 (by decide +kernel) )) scalar065_10)

theorem coefficient_0719_0608 :
    rowColumnCheck integerGrams directData pair0719 608 = true :=
  row_decoded_column integerGrams directData pair0719 pair0608 608 pair_query0608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0608 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719
    pair0608 11 48 9 50 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0719.permutations pair_query0608.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0719 pair0608 719 608 221 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0719 pair_query0608
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 50 48 136 1 32 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0746 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    50 9 48 85 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0787 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 50 11 85 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3225
    ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 9 11 136 1 28 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1142
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0719_0662 :
    rowColumnCheck integerGrams directData pair0719 662 = true :=
  row_decoded_column integerGrams directData pair0719 pair0662 662 pair_query0662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0662 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719 pair0662 11 48 10 47 0 0 0 0 0 pair_query0719.permutations pair_query0662.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0719 pair0662 719 662 221 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0719 pair_query0662 holo_map221 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 47 48 8 1 32 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 47 10 48 213 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 47 11 213 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3226 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 10 11 8 1 18 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0742 (by decide +kernel) )) scalar065_10)

theorem coefficient_0719_0719 :
    rowColumnCheck integerGrams directData pair0719 719 = true :=
  row_decoded_column integerGrams directData pair0719 pair0719 719 pair_query0719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0719 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719
    pair0719 11 48 11 48 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0719.permutations pair_query0719.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0719 pair0719 719 719 221 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0719 pair_query0719 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 48 48 0 0 11 48 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0785 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48
    11 48 221 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0785 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 48 11 221 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3227
    ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 11 11 0 0 48 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3264 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3227 (by decide +kernel) )) scalar056_13)

theorem coefficient_0719_0884 :
    rowColumnCheck integerGrams directData pair0719 884 = true :=
  row_decoded_column integerGrams directData pair0719 pair0884 884 pair_query0884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair0884 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719
    pair0884 11 48 14 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0719.permutations pair_query0884.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0719 pair0884 719 884 221 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0719 pair_query0884
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 51 48 12 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0751 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    51 14 48 209 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0788 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 51 11 209 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3230
    ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 14 11 12 2 6 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0719_1895 :
    rowColumnCheck integerGrams directData pair0719 1895 = true :=
  row_decoded_column integerGrams directData pair0719 pair1895 1895 pair_query1895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair1895 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0719
    pair1895 11 48 39 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0719.permutations pair_query1895.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0719 pair1895 719 1895 221 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0719 pair_query1895
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 62 48 77 3 4 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0776 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    62 39 48 144 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0799 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 62 11 144 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3255 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 62 39 11 77 3 14 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3278 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_0719_1970 :
    rowColumnCheck integerGrams directData pair0719 1970 = true :=
  row_decoded_column integerGrams directData pair0719 pair1970 1970 pair_query1970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0719 pair1970 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0719 pair1970 11 48 42 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0719.permutations
    pair_query1970.permutations (row_hnum_of_cached_queries integerGrams directData pair0719 pair1970 719 1970 221 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0719
    pair_query1970 holo_map221 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 59 48 129 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0779 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    59 42 48 92 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0796 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 42 59 11 92 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3258
    ordered_query3964 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 59 42 11 129 2 23 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3275 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0720_0118 :
    rowColumnCheck integerGrams directData pair0720 118 = true :=
  row_decoded_column integerGrams directData pair0720 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720 pair0118 11 49 1 52 0 0 0 0 0 pair_query0720.permutations pair_query0118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0720 pair0118 720 118 93 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0720 pair_query0118 holo_map093 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 52
    49 204 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 52 1 49 145 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0789 ordered_query0116 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 1 52 11 145 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 1 11 204 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0720_0373 :
    rowColumnCheck integerGrams directData pair0720 373 = true :=
  row_decoded_column integerGrams directData pair0720 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0373 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720
    pair0373 11 49 5 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0720.permutations pair_query0373.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0720 pair0373 720 373 93 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0720 pair_query0373 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 53 49 200 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 53 5 49 149 3 5 4 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0790 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 53 11 149 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3288 ordered_query3562
    mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 5 11 200 2 6 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) )) scalar056_06)

theorem coefficient_0720_0548 :
    rowColumnCheck integerGrams directData pair0720 548 = true :=
  row_decoded_column integerGrams directData pair0720 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0548 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720 pair0548 11 49 8 48 0 0 0 0 0 pair_query0720.permutations pair_query0548.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0720 pair0548 720 548 93 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0720 pair_query0548 holo_map093 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 48
    49 128 1 12 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 48 8 49 221 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0785 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 8 48 11 221 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3291 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 8 11 128 1 28 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1122 (by decide +kernel) )) scalar065_10)

theorem coefficient_0720_0605 :
    rowColumnCheck integerGrams directData pair0720 605 = true :=
  row_decoded_column integerGrams directData pair0720 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0605 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720 pair0605 11 49 9 47 0 0 0 0 0 pair_query0720.permutations pair_query0605.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0720 pair0605 720 605 93 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0720 pair_query0605 holo_map093 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 47
    49 136 1 32 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 47 9 49 213 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 47 11 213 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3292 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 9 11 136 1 18 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0614
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0742 (by decide +kernel) )) scalar065_10)

theorem coefficient_0720_0665 :
    rowColumnCheck integerGrams directData pair0720 665 = true :=
  row_decoded_column integerGrams directData pair0720 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0665 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720
    pair0665 11 49 10 50 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0720.permutations pair_query0665.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0720 pair0665 720 665 93 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0720 pair_query0665 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 50 49 8 1 32 38 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0747 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 50 10 49 85 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0787 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 50 11 85 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3361 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 10 11 8 1 28 22 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1142 (by decide +kernel) )) scalar036_01)

theorem coefficient_0720_0720 :
    rowColumnCheck integerGrams directData pair0720 720 = true :=
  row_decoded_column integerGrams directData pair0720 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0720 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720
    pair0720 11 49 11 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0720.permutations pair_query0720.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0720 pair0720 720 720 93 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0720 pair_query0720 holo_map093 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 49 49 0 0 11 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0786 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 11 49 93 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0786 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 49 11 93 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3294 ordered_query3294 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 11 11 0 0 49 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3294 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0720_0831 :
    rowColumnCheck integerGrams directData pair0720 831 = true :=
  row_decoded_column integerGrams directData pair0720 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair0831 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0720 pair0831 11 49 13 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0720.permutations
    pair_query0831.permutations (row_hnum_of_cached_queries integerGrams directData pair0720 pair0831 720 831 93 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0720
    pair_query0831 holo_map093 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 51 49 140 2 23 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    51 13 49 209 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0788 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 51 11 209 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3296 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    51 13 11 140 2 6 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3334 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0194 (by decide +kernel) )) scalar056_02)

theorem coefficient_0720_1867 :
    rowColumnCheck integerGrams directData pair0720 1867 = true :=
  row_decoded_column integerGrams directData pair0720 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair1867 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0720 pair1867 11 49 38 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0720.permutations
    pair_query1867.permutations (row_hnum_of_cached_queries integerGrams directData pair0720 pair1867 720 1867 93 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0720
    pair_query1867 holo_map093 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 62 49 205 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0775 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    62 38 49 144 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0799 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 62 11 144 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3321 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 62 38 11 205 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3345 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0720_1969 :
    rowColumnCheck integerGrams directData pair0720 1969 = true :=
  row_decoded_column integerGrams directData pair0720 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0720 pair1969 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0720
    pair1969 11 49 42 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0720.permutations pair_query1969.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0720 pair1969 720 1969 93 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0720 pair_query1969 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 58 49 129 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0779 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 58 42 49 220 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0795 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 42 58 11 220 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3325 ordered_query3897
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 42 11 129 2 22 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3341 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0721_0052 :
    rowColumnCheck integerGrams directData pair0721 52 = true :=
  row_decoded_column integerGrams directData pair0721 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0052 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0721 pair0052 11 50 0 52 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0721.permutations
    pair_query0052.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair0052 721 52 85 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query0052 holo_map085 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 52 50 196 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    52 0 50 145 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0789 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 52 11 145 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3350
    ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 0 11 196 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3402 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0721_0311 :
    rowColumnCheck integerGrams directData pair0721 311 = true :=
  row_decoded_column integerGrams directData pair0721 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0721 pair0311 11 50 4 53 0 0 0 0 0 pair_query0721.permutations pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0721 pair0311 721 311 85 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0721 pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4
    53 50 192 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 53 4 50 149 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0790 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 4 53 11 149 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3354 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 4 11 192 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0279 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0721_0547 :
    rowColumnCheck integerGrams directData pair0721 547 = true :=
  row_decoded_column integerGrams directData pair0721 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0547 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0721 pair0547 11 50 8 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0721.permutations
    pair_query0547.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair0547 721 547 85 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query0547 holo_map085 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 47 50 128 1 12 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0745 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    47 8 50 213 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0784 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 8 47 11 213 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3358
    ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 8 11 128 1 18 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0722
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0721_0606 :
    rowColumnCheck integerGrams directData pair0721 606 = true :=
  row_decoded_column integerGrams directData pair0721 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0606 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0721 pair0606 11 50 9 48 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0721.permutations
    pair_query0606.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair0606 721 606 85 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query0606 holo_map085 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 48 50 136 1 32 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0746 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1308 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 48 9 50 221 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0785 ordered_query0653 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 48 11 221 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3359 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 48 9 11 136 1 38 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3398 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1542 (by decide +kernel) )) scalar063_00)

theorem coefficient_0721_0664 :
    rowColumnCheck integerGrams directData pair0721 664 = true :=
  row_decoded_column integerGrams directData pair0721 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0664 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0721 pair0664 11 50 10 49 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0721.permutations
    pair_query0664.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair0664 721 664 85 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query0664 holo_map085 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 49 50 8 1 32 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0747 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    49 10 50 93 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0786 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 49 11 93 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3360
    ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 10 11 8 1 38 22 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3399 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1542
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0721_0721 :
    rowColumnCheck integerGrams directData pair0721 721 = true :=
  row_decoded_column integerGrams directData pair0721 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0721 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0721
    pair0721 11 50 11 50 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0721.permutations pair_query0721.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0721 pair0721 721 721 85 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0721 pair_query0721 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 50 50 0 0 11 50 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0787 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 50 11 50 85 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0787 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 50 11 85 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3361
    mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 11 11 0 0 50 11 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3361 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0721_0777 :
    rowColumnCheck integerGrams directData pair0721 777 = true :=
  row_decoded_column integerGrams directData pair0721 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair0777 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0721 pair0777 11 50 12 51 0 0 0 0 0 pair_query0721.permutations pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0721 pair0777 721 777 85 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0721 pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 51 50 132 2 21 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 51 12 50 209 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0788 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 51 11 209 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3362 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 12 11 132 2 6 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0815 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0721_1230 :
    rowColumnCheck integerGrams directData pair0721 1230 = true :=
  row_decoded_column integerGrams directData pair0721 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1230 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0721 pair1230 11 50 21 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0721.permutations
    pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair1230 721 1230 85 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 54 50 130 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0758 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    54 21 50 215 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0791 ordered_query1457 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 21 54 11 215 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3371
    ordered_query3629 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 21 11 130 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3404 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0721_1525 :
    rowColumnCheck integerGrams directData pair0721 1525 = true :=
  row_decoded_column integerGrams directData pair0721 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1525 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0721 pair1525 11 50 28 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0721.permutations
    pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair1525 721 1525 85 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 55 50 162 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0765 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    55 28 50 247 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0792 ordered_query1926 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 28 55 11 247 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3378
    ordered_query3696 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 28 11 162 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3405 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0721_1771 :
    rowColumnCheck integerGrams directData pair0721 1771 = true :=
  row_decoded_column integerGrams directData pair0721 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1771 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0721 pair1771 11 50 35 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0721.permutations
    pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair1771 721 1771 85 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 56 50 160 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0772 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 56 35 50 245 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0793 ordered_query2395 mixed_map245 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 35 56 11 245 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3385 ordered_query3763 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    56 35 11 160 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3406 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0721_1838 :
    rowColumnCheck integerGrams directData pair0721 1838 = true :=
  row_decoded_column integerGrams directData pair0721 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0721 pair1838 11 50 37 62 0 0 0 0 0 pair_query0721.permutations pair_query1838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0721 pair1838 721 1838 85 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0721 pair_query1838 holo_map085 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    37 62 50 197 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0774 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 62 37 50 144 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0799 ordered_query2529 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 62 11 144 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3387 ordered_query4165
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 37 11 197 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3412 ordered_query2490 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0721_1949 :
    rowColumnCheck integerGrams directData pair0721 1949 = true :=
  row_decoded_column integerGrams directData pair0721 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1949 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0721 pair1949 11 50 41 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0721.permutations
    pair_query1949.permutations (row_hnum_of_cached_queries integerGrams directData pair0721 pair1949 721 1949 85 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0721
    pair_query1949 holo_map085 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 41 63 50 193 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0778 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    63 41 50 148 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0800 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 41 63 11 148 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3391
    ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 41 11 193 3 14 13 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3413 ordered_query2758 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0721_1968 :
    rowColumnCheck integerGrams directData pair0721 1968 = true :=
  row_decoded_column integerGrams directData pair0721 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0721 pair1968 11 50 42 57 0 0 0 0 0 pair_query0721.permutations pair_query1968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0721 pair1968 721 1968 85 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0721 pair_query1968 holo_map085 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    42 57 50 129 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0779 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 57 42 50 212 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0794 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 57 11 212 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3392 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 42 11 129 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3407 ordered_query2825 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0721_1996 :
    rowColumnCheck integerGrams directData pair0721 1996 = true :=
  row_decoded_column integerGrams directData pair0721 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0721 pair1996 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0721
    pair1996 11 50 43 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0721.permutations pair_query1996.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0721 pair1996 721 1996 85 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0721 pair_query1996 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 43 61 50 133 3 5 17 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0780
    ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 61 43 50 208 3 5 17 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0798 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 61 11 208 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3393 ordered_query4098
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 61 43 11 133 3 14 13 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3411 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_0722_0248 :
    rowColumnCheck integerGrams directData pair0722 248 = true :=
  row_decoded_column integerGrams directData pair0722 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722 pair0248 11 51 3 53 0 0 0 0 0 pair_query0722.permutations pair_query0248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0722 pair0248 722 248 209 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0722 pair_query0248 holo_map209 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3
    53 51 68 1 13 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 53 3 51 149 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0790 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 53 11 149 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 3 11 68 1 28 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1123 (by decide +kernel) )) scalar065_10)

theorem coefficient_0722_0493 :
    rowColumnCheck integerGrams directData pair0722 493 = true :=
  row_decoded_column integerGrams directData pair0722 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0493 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722
    pair0493 11 51 7 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0722.permutations pair_query0493.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0722 pair0493 722 493 209 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0722 pair_query0493
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 52 51 64 1 23 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0744 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    52 7 51 145 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0789 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 52 11 145 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3424
    ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 7 11 64 1 38 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0722_0722 :
    rowColumnCheck integerGrams directData pair0722 722 = true :=
  row_decoded_column integerGrams directData pair0722 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0722 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722
    pair0722 11 51 11 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0722.permutations pair_query0722.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0722 pair0722 722 722 209 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0722 pair_query0722 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 51 51 0 0 11 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0788 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 51
    11 51 209 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0788 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 51 11 209 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3428
    ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 11 11 0 0 51 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3428 (by decide +kernel) )) scalar056_13)

theorem coefficient_0722_0776 :
    rowColumnCheck integerGrams directData pair0722 776 = true :=
  row_decoded_column integerGrams directData pair0722 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0776 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722 pair0776 11 51 12 50 0 0 0 0 0 pair_query0722.permutations pair_query0776.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0722 pair0776 722 776 209 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0722 pair_query0776 holo_map209 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 50 51 132 2 21 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 50 12 51 85 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0787 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 50 11 85 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 12 11 132 2 15 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0815 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0722_0829 :
    rowColumnCheck integerGrams directData pair0722 829 = true :=
  row_decoded_column integerGrams directData pair0722 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0829 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0722 pair0829 11 51 13 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0722.permutations
    pair_query0829.permutations (row_hnum_of_cached_queries integerGrams directData pair0722 pair0829 722 829 209 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0722
    pair_query0829 holo_map209 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 49 51 140 2 23 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    49 13 51 93 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0786 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 49 11 93 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3430
    ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 13 11 140 2 15 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3466 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0722_0881 :
    rowColumnCheck integerGrams directData pair0722 881 = true :=
  row_decoded_column integerGrams directData pair0722 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0881 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722
    pair0881 11 51 14 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0722.permutations pair_query0881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0722 pair0881 722 881 209 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0722 pair_query0881
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 48 51 12 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0751 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 14 51 221 3 4 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0785 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 48 11 221 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3431 ordered_query3227
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 14 11 12 2 15 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) )) scalar056_06)

theorem coefficient_0722_0932 :
    rowColumnCheck integerGrams directData pair0722 932 = true :=
  row_decoded_column integerGrams directData pair0722 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair0932 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722 pair0932 11 51 15 47 0 0 0 0 0 pair_query0722.permutations pair_query0932.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0722 pair0932 722 932 209 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0722 pair_query0932 holo_map209 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 47 51 4 1 23 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0928 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 47 15 51 213 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 47 11 213 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3432 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 15 11 4 1 18 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0753 (by decide +kernel) )) scalar065_10)

theorem coefficient_0722_1923 :
    rowColumnCheck integerGrams directData pair0722 1923 = true :=
  row_decoded_column integerGrams directData pair0722 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair1923 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0722
    pair1923 11 51 40 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0722.permutations pair_query1923.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0722 pair1923 722 1923 209 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0722 pair_query1923
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 40 63 51 69 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0777 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    63 40 51 148 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0800 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 63 11 148 3 15 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3457
    ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 40 11 69 2 22 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3480 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0722_1995 :
    rowColumnCheck integerGrams directData pair0722 1995 = true :=
  row_decoded_column integerGrams directData pair0722 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0722 pair1995 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0722 pair1995 11 51 43 60 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0722.permutations
    pair_query1995.permutations (row_hnum_of_cached_queries integerGrams directData pair0722 pair1995 722 1995 209 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0722
    pair_query1995 holo_map209 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 43 60 51 133 3 5 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0780 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    60 43 51 84 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0797 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 60 11 84 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3460 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 60 43 11 133 3 15 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3477 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0723_0050 :
    rowColumnCheck integerGrams directData pair0723 50 = true :=
  row_decoded_column integerGrams directData pair0723 pair0050 50 pair_query0050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0050 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0723 pair0050 11 52 0 50 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0723.permutations
    pair_query0050.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair0050 723 50 145 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query0050 holo_map145 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 50 52 196 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    50 0 52 85 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0787 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 50 11 85 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 0 11 196 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3534 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0723_0115 :
    rowColumnCheck integerGrams directData pair0723 115 = true :=
  row_decoded_column integerGrams directData pair0723 pair0115 115 pair_query0115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0723 pair0115 11 52 1 49 0 0 0 0 0 pair_query0723.permutations pair_query0115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0723 pair0115 723 115 145 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0723 pair_query0115 holo_map145 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    1 49 52 204 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 49 1 52 93 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0786 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 49 11 93 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 1 11 204 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0723_0179 :
    rowColumnCheck integerGrams directData pair0723 179 = true :=
  row_decoded_column integerGrams directData pair0723 pair0179 179 pair_query0179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0723 pair0179 11 52 2 48 0 0 0 0 0 pair_query0723.permutations pair_query0179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0723 pair0179 723 179 145 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0723 pair_query0179 holo_map145 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    2 48 52 76 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 48 2 52 221 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0785 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 48 11 221 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 2 11 76 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0723_0242 :
    rowColumnCheck integerGrams directData pair0723 242 = true :=
  row_decoded_column integerGrams directData pair0723 pair0242 242 pair_query0242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0242 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0723 pair0242 11 52 3 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0723.permutations
    pair_query0242.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair0242 723 242 145 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query0242 holo_map145 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 47 52 68 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0740 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    47 3 52 213 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0784 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 47 11 213 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3487
    ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 3 11 68 1 18 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0723
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0723_0492 :
    rowColumnCheck integerGrams directData pair0723 492 = true :=
  row_decoded_column integerGrams directData pair0723 pair0492 492 pair_query0492.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0492 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0723 pair0492 11 52 7 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0723.permutations
    pair_query0492.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair0492 723 492 145 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query0492 holo_map145 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 51 52 64 1 23 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0744 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 51 7 52 209 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0788 ordered_query0521 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 51 11 209 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3491 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 7 11 64 1 28 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3535 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153 (by decide +kernel) )) scalar063_00)

theorem coefficient_0723_0723 :
    rowColumnCheck integerGrams directData pair0723 723 = true :=
  row_decoded_column integerGrams directData pair0723 pair0723 723 pair_query0723.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0723 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0723
    pair0723 11 52 11 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0723.permutations pair_query0723.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0723 pair0723 723 723 145 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0723 pair_query0723 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 52 52 0 0 11 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0789 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52
    11 52 145 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0789 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 52 11 145 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3495
    ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 11 11 0 0 52 11 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3495 (by decide +kernel) )) scalar063_06)

theorem coefficient_0723_0938 :
    rowColumnCheck integerGrams directData pair0723 938 = true :=
  row_decoded_column integerGrams directData pair0723 pair0938 938 pair_query0938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair0938 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0723 pair0938 11 52 15 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0723.permutations
    pair_query0938.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair0938 723 938 145 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query0938 holo_map145 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 53 52 4 1 23 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0752 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    53 15 52 149 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0790 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 53 11 149 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3499
    ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 15 11 4 1 28 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3537 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0723_1137 :
    rowColumnCheck integerGrams directData pair0723 1137 = true :=
  row_decoded_column integerGrams directData pair0723 pair1137 1137 pair_query1137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1137 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0723 pair1137 11 52 19 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0723.permutations
    pair_query1137.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair1137 723 1137 145 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query1137 holo_map145 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 54 52 70 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0756 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    54 19 52 215 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0791 ordered_query1325 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 19 54 11 215 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3503
    ordered_query3629 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 19 11 70 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3538 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0723_1446 :
    rowColumnCheck integerGrams directData pair0723 1446 = true :=
  row_decoded_column integerGrams directData pair0723 pair1446 1446 pair_query1446.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1446 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0723 pair1446 11 52 26 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0723.permutations
    pair_query1446.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair1446 723 1446 145 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query1446 holo_map145 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 55 52 102 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0763 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    55 26 52 247 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0792 ordered_query1794 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 26 55 11 247 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3510
    ordered_query3696 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 26 11 102 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3539 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0723_1706 :
    rowColumnCheck integerGrams directData pair0723 1706 = true :=
  row_decoded_column integerGrams directData pair0723 pair1706 1706 pair_query1706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1706 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0723 pair1706 11 52 33 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0723.permutations
    pair_query1706.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair1706 723 1706 145 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query1706 holo_map145 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 56 52 100 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0770 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 56 33 52 245 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0793 ordered_query2263 mixed_map245 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 33 56 11 245 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3517 ordered_query3763 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    56 33 11 100 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3540 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0723_1836 :
    rowColumnCheck integerGrams directData pair0723 1836 = true :=
  row_decoded_column integerGrams directData pair0723 pair1836 1836 pair_query1836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1836 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0723 pair1836 11 52 37 60 0 0 0 0 0 pair_query0723.permutations pair_query1836.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0723 pair1836 723 1836 145 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0723 pair_query1836 holo_map145 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    11 37 60 52 197 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0774 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 60 37 52 84 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0797 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 60 11 84 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query4031
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 37 11 197 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3544 ordered_query2490 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0723_1864 :
    rowColumnCheck integerGrams directData pair0723 1864 = true :=
  row_decoded_column integerGrams directData pair0723 pair1864 1864 pair_query1864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1864 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0723
    pair1864 11 52 38 59 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0723.permutations pair_query1864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0723 pair1864 723 1864 145 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0723 pair_query1864 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 59 52 205 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0775 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 38 52 92 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0796 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 59 11 92 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3522 ordered_query3964
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59 38 11 205 3 15 9 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3543 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0723_1891 :
    rowColumnCheck integerGrams directData pair0723 1891 = true :=
  row_decoded_column integerGrams directData pair0723 pair1891 1891 pair_query1891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1891 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0723 pair1891 11 52 39 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0723.permutations
    pair_query1891.permutations (row_hnum_of_cached_queries integerGrams directData pair0723 pair1891 723 1891 145 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0723
    pair_query1891 holo_map145 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 58 52 77 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0776 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    58 39 52 220 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0795 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 58 11 220 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3523 ordered_query3897 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    58 39 11 77 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3542 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0723_1917 :
    rowColumnCheck integerGrams directData pair0723 1917 = true :=
  row_decoded_column integerGrams directData pair0723 pair1917 1917 pair_query1917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0723 pair1917 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0723 pair1917 11 52 40 57 0 0 0 0 0 pair_query0723.permutations pair_query1917.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0723 pair1917 723 1917 145 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0723 pair_query1917 holo_map145 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    11 40 57 52 69 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0777 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 57 40 52 212 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0794 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 57 11 212 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3524 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 40 11 69 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query2691 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0724_0246 :
    rowColumnCheck integerGrams directData pair0724 246 = true :=
  row_decoded_column integerGrams directData pair0724 pair0246 246 pair_query0246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0724 pair0246 11 53 3 51 0 0 0 0 0 pair_query0724.permutations pair_query0246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0724 pair0246 724 246 149 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0724 pair_query0246 holo_map149 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 51
    53 68 1 13 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 51 3 53 209 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0788 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 51 11 209 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 3 11 68 1 38 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1523 (by decide +kernel) )) scalar065_10)

theorem coefficient_0724_0308 :
    rowColumnCheck integerGrams directData pair0724 308 = true :=
  row_decoded_column integerGrams directData pair0724 pair0308 308 pair_query0308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0308 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0724 pair0308 11 53 4 50 0 0 0 0 0 pair_query0724.permutations pair_query0308.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0724 pair0308 724 308 149 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0724 pair_query0308 holo_map149 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 50
    53 192 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 50 4 53 85 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0787 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 50 11 85 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 4 11 192 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0279
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0724_0369 :
    rowColumnCheck integerGrams directData pair0724 369 = true :=
  row_decoded_column integerGrams directData pair0724 pair0369 369 pair_query0369.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0369 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0724
    pair0369 11 53 5 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0724.permutations pair_query0369.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0724 pair0369 724 369 149 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0724 pair_query0369 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 49 53 200 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 5 53 93 3 4 5 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0786 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 49 11 93 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3556 ordered_query3294
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 5 11 200 2 15 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) )) scalar056_06)

theorem coefficient_0724_0429 :
    rowColumnCheck integerGrams directData pair0724 429 = true :=
  row_decoded_column integerGrams directData pair0724 pair0429 429 pair_query0429.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0429 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0724 pair0429 11 53 6 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0724.permutations
    pair_query0429.permutations (row_hnum_of_cached_queries integerGrams directData pair0724 pair0429 724 429 149 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0724
    pair_query0429 holo_map149 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 48 53 72 2 23 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    48 6 53 221 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0785 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 48 11 221 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3557 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    48 6 11 72 2 15 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3599 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0446 (by decide +kernel) )) scalar056_02)

theorem coefficient_0724_0488 :
    rowColumnCheck integerGrams directData pair0724 488 = true :=
  row_decoded_column integerGrams directData pair0724 pair0488 488 pair_query0488.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0488 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0724 pair0488 11 53 7 47 0 0 0 0 0 pair_query0724.permutations pair_query0488.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0724 pair0488 724 488 149 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0724 pair_query0488 holo_map149 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 47
    53 64 1 23 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0928 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 47 7 53 213 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 47 11 213 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3558 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 7 11 64 1 18 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0753 (by decide +kernel) )) scalar065_10)

theorem coefficient_0724_0724 :
    rowColumnCheck integerGrams directData pair0724 724 = true :=
  row_decoded_column integerGrams directData pair0724 pair0724 724 pair_query0724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0724 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0724
    pair0724 11 53 11 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0724.permutations pair_query0724.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0724 pair0724 724 724 149 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0724 pair_query0724 holo_map149 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 53 53 0 0 11 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0790 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 53 11 53 149 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0790 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 53 11 149 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3562 ordered_query3562
    mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 11 11 0 0 53 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3562 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0724_0937 :
    rowColumnCheck integerGrams directData pair0724 937 = true :=
  row_decoded_column integerGrams directData pair0724 pair0937 937 pair_query0937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0724 pair0937 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0724
    pair0937 11 53 15 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0724.permutations pair_query0937.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0724 pair0937 724 937 149 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0724 pair_query0937 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 52 53 4 1 23 28 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0752 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 15 53 145 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0789 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 52 11 145 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3566 ordered_query3495
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 15 11 4 1 38 33 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3603 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553 (by decide +kernel) )) scalar036_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
